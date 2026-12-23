import Canon.CobordismSingularities.Structured.Proofs.Collar.ClassConfig
import Canon.CobordismSingularities.Structured.Proofs.Collar.SubDeform

/-!
# Equivariant maps on class configurations

An equivariant map of spaces of frames gives a map of classes, and a continuous family of such
maps moves classes continuously.  Moved, at each parameter, by an equivariant map, a class
configuration stays one: over a point of the target the points are those over its preimages, and
cones commute with unions.  So equivariant homotopies deform class configurations into class
configurations, and an injective map reflects them.

## Main definitions

* `CobordismSingularities.Collar.mapClassFun`, `mapClass`, `mapClassFamily`: the maps of classes.

## Main results

* `CobordismSingularities.Collar.IsClassConfig.of_pointMap`: moved configurations.
* `CobordismSingularities.Collar.IsClassConfig.of_mapValue`: injective maps reflect them.
* `CobordismSingularities.Collar.deformsInto_classConfigSub`, `deformsInto_classLowerSub`.
-/

open CategoryTheory Set Canon Canon.Bordism HigherCat
open CobordismLow.Opens (fieldBord value atTime deformValue fieldBordMap mapValue)
open CobordismSingularities.Excision

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

variable {n k : ℕ} {X : SingularityShape n (k + 1)} {P Q : Type}
  [TopologicalSpace P] [TopologicalSpace Q]
  [MulAction (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) P]
  [MulAction (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) Q]

/-! ### The maps of classes -/

/-- An equivariant map of points, on classes. -/
def mapClassFun (c : P → Q)
    (hc : ∀ (g : Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) u, c (g • u) = g • c u) :
    (classType X P).Value → (classType X Q).Value :=
  Quotient.map (fun x ↦ (x.1, c x.2)) fun _ _ ⟨g, h₁, h₂⟩ ↦
    ⟨g, h₁, (hc g _).symm.trans (congrArg c h₂)⟩

variable {c : P → Q}
  (hc : ∀ (g : Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) u, c (g • u) = g • c u)

/-- The moved class of a representative. -/
theorem mapClassFun_classMk (v : ConfigValue X) (u : P) :
    mapClassFun c hc (classMk v u) = classMk v (c u) :=
  rfl

/-- The codimension of a moved class. -/
theorem classCodim_mapClassFun (x : (classType X P).Value) :
    classCodim (mapClassFun c hc x) = classCodim x := by
  obtain ⟨v, u, rfl⟩ := exists_classMk_eq x
  rfl

/-- A moved class has the representative `(v, u')` exactly when the class has one `(v, u)` with
`u` a preimage of `u'`. -/
theorem mapClassFun_eq_classMk_iff {x : (classType X P).Value} {v : ConfigValue X} {u' : Q} :
    mapClassFun c hc x = classMk v u' ↔ ∃ u, c u = u' ∧ x = classMk v u := by
  constructor
  · intro h
    obtain ⟨w, u, rfl⟩ := exists_classMk_eq x
    obtain ⟨g, h₁, h₂⟩ := classMk_eq_classMk_iff.1 h
    exact ⟨g • u, (hc g u).trans h₂, classMk_eq_classMk_iff.2 ⟨g, h₁, rfl⟩⟩
  · rintro ⟨u, rfl, rfl⟩
    rfl

/-- An injective equivariant map is injective on classes. -/
theorem mapClassFun_injective (hinj : Function.Injective c) :
    Function.Injective (mapClassFun (X := X) c hc) := by
  intro x y h
  obtain ⟨v, u, rfl⟩ := exists_classMk_eq y
  obtain ⟨u', hu, rfl⟩ := (mapClassFun_eq_classMk_iff hc).1 h
  rw [hinj hu]

/-- An equivariant continuous map, as a continuous map of classes. -/
def mapClass (c : C(P, Q))
    (hc : ∀ (g : Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) u, c (g • u) = g • c u) :
    C((classType X P).Value, (classType X Q).Value) where
  toFun := mapClassFun c hc
  continuous_toFun := Continuous.quotient_map'
    (continuous_fst.prodMk (c.continuous.comp continuous_snd)) _

/-- All maps of classes keep the admissible ones. -/
theorem isAdmissible_mapClass (c : C(P, Q))
    (hc : ∀ (g : Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) u, c (g • u) = g • c u)
    (W : Submodule ℝ (Canon.Bordism.Ambient n)) (x : (classType X P).Value)
    (_ : (classType X P).IsAdmissible W x) :
    (classType X Q).IsAdmissible W (mapClass c hc x) :=
  trivial

variable {T : Type} [TopologicalSpace T]

/-- A continuous family of equivariant maps on classes, as one map. -/
def mapClassFamily [ContinuousConstSMul (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) P]
    (L : C(T × P, Q))
    (hL : ∀ t (g : Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) u, L (t, g • u) = g • L (t, u)) :
    C(T × (classType X P).Value, (classType X Q).Value) where
  toFun q := mapClassFun (fun u ↦ L (q.1, u)) (hL q.1) q.2
  continuous_toFun := by
    refine (IsOpenQuotientMap.id.prodMap isOpenQuotientMap_classMk).continuous_comp_iff.1 ?_
    exact continuous_quotient_mk'.comp ((continuous_fst.comp continuous_snd).prodMk
      (L.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))

/-! ### Moved configurations -/

section Move

variable {m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}

/-- The folded points with representatives of a family whose classes are moved, at each
parameter, by an equivariant map. -/
theorem mem_liftStrata_pointMap_iff {fam : BordismFamily n m K a.len}
    {φ : TangentField (classType X P) fam.total} {ψ : TangentField (classType X Q) fam.total}
    {c : Canon.TopologicalSimplex a.len → P → Q}
    (hc : ∀ s (g : Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) u, c s (g • u) = g • c s u)
    (hv : ∀ p : fam.total, ψ.value p = mapClassFun (c p.1.2) (hc p.1.2) (φ.value p)) (β : Fin m)
    (z : Point n a.len × (ConfigValue X × Q)) :
    z ∈ liftStrata (⟨fam, ψ⟩ : StructuredFamily (fieldStructure (classType X Q)) m K a) β ↔
      ∃ u, c z.1.2 u = z.2.2 ∧ (z.1, (z.2.1, u)) ∈
        liftStrata (⟨fam, φ⟩ : StructuredFamily (fieldStructure (classType X P)) m K a) β := by
  constructor
  · rintro ⟨p, hp, hval, he⟩
    have h' : mapClassFun (c p.2) (hc p.2) (φ.value ⟨p, fam.mem_total_of_mem_part hp⟩) =
        classMk z.2.1 z.2.2 := (hv ⟨p, fam.mem_total_of_mem_part hp⟩).symm.trans hval
    obtain ⟨u, hu, hu'⟩ := (mapClassFun_eq_classMk_iff (hc p.2)).1 h'
    have hs : z.1.2 = p.2 := (congrArg (fun w : Point n a.len ↦ w.2) he :)
    exact ⟨u, hs ▸ hu, p, hp, hu', he⟩
  · rintro ⟨u, hu, p, hp, hval, he⟩
    have hs : z.1.2 = p.2 := (congrArg (fun w : Point n a.len ↦ w.2) he :)
    refine ⟨p, hp, ?_, he⟩
    refine (hv ⟨p, fam.mem_total_of_mem_part hp⟩).trans ?_
    refine (congrArg (mapClassFun (c p.2) (hc p.2)) hval).trans ?_
    rw [mapClassFun_classMk, ← hs, hu]

/-- **Moved configurations.** Classes moved, at each parameter, by an equivariant map are class
configurations. -/
theorem IsClassConfig.of_pointMap {fam : BordismFamily n m K a.len}
    {φ : TangentField (classType X P) fam.total} {ψ : TangentField (classType X Q) fam.total}
    {c : Canon.TopologicalSimplex a.len → P → Q}
    (hc : ∀ s (g : Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) u, c s (g • u) = g • c s u)
    (hv : ∀ p : fam.total, ψ.value p = mapClassFun (c p.1.2) (hc p.1.2) (φ.value p))
    (hσ : IsClassConfig (⟨fam, φ⟩ : StructuredFamily (fieldStructure (classType X P)) m K a)) :
    IsClassConfig (⟨fam, ψ⟩ : StructuredFamily (fieldStructure (classType X Q)) m K a) := by
  have hcodim : ∀ p : fam.total, classCodim (ψ.value p) = classCodim (φ.value p) := fun p ↦ by
    rw [hv p]
    exact classCodim_mapClassFun _ _
  intro β
  refine ⟨fun p hp ↦ ?_, fun p hp v u' he y hy hfold ↦ ?_, fun p hp ↦ ?_,
    fun p hp v u' he hpos ↦ ?_, fun i q₀ hq₀ ↦ ?_⟩
  · exact (hcodim p).symm ▸ (hσ β).standIn p hp
  · obtain ⟨u, -, hu⟩ := (mapClassFun_eq_classMk_iff (hc p.1.2)).1 ((hv p).symm.trans he)
    obtain ⟨h, h'⟩ := (hσ β).invariant p hp v u hu y hy hfold
    refine ⟨h, (hv _).trans ?_⟩
    exact (congrArg (mapClassFun (c p.1.2) (hc p.1.2)) h').trans (hv p).symm
  · intro q hq
    exact (hσ β).support p hp q (by
      have e := hcodim p
      exact fun h ↦ hq (e.symm ▸ h))
  · obtain ⟨u, -, hu⟩ := (mapClassFun_eq_classMk_iff (hc p.1.2)).1 ((hv p).symm.trans he)
    exact (hσ β).frame p hp v u hu hpos
  · obtain ⟨O, hO, hq, r, hr, hiff⟩ := (hσ β).collar i q₀ hq₀
    refine ⟨O, hO, hq, r, hr, fun z hzO hzi hzr ↦ ?_⟩
    rw [mem_liftStrata_pointMap_iff hc hv β z]
    constructor
    · rintro ⟨u, hu, hz⟩
      obtain ⟨zS, hS, x, hx, j, zE, hE, r', hr', h₁, h₂, h₃⟩ :=
        (hiff (z.1, (z.2.1, u)) hzO hzi hzr).1 hz
      refine ⟨zS, ?_, x, hx, j, zE, hE, r', hr', h₁, h₂, h₃⟩
      refine (mem_liftStrata_pointMap_iff hc hv β _).2 ⟨u, ?_, hS⟩
      rw [← show z.1.2 = zS.1.2 from (congrArg (fun w : Point n a.len ↦ w.2) h₁ :)]
      exact hu
    · rintro ⟨zS, hS, x, hx, j, zE, hE, r', hr', h₁, h₂, h₃⟩
      obtain ⟨u, hu, hzS⟩ := (mem_liftStrata_pointMap_iff hc hv β _).1 hS
      refine ⟨u, ?_, (hiff (z.1, (z.2.1, u)) hzO hzi hzr).2
        ⟨zS, hzS, x, hx, j, zE, hE, r', hr', h₁, h₂, h₃⟩⟩
      rw [show z.1.2 = zS.1.2 from (congrArg (fun w : Point n a.len ↦ w.2) h₁ :)]
      exact hu

/-- **Injective maps reflect configurations.** -/
theorem IsClassConfig.of_mapValue (c : C(P, Q))
    (hc : ∀ (g : Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) u, c (g • u) = g • c u)
    (hinj : Function.Injective c) {σ : StructuredFamily (fieldStructure (classType X P)) m K a}
    {h : ∀ p : σ.family.total, (classType X Q).IsAdmissible (verticalTangent σ.family.total p.1)
      (mapClass c hc (value σ p))}
    (hσ : IsClassConfig (mapValue (mapClass c hc) σ h)) : IsClassConfig σ := by
  obtain ⟨fam, φ⟩ := σ
  let ψ : TangentField (classType X Q) fam.total :=
    (mapValue (mapClass c hc) ⟨fam, φ⟩ h).str
  have hv : ∀ p : fam.total, ψ.value p = mapClassFun c hc (φ.value p) := fun _ ↦ rfl
  have hlift : ∀ (β : Fin m) (z : Point n a.len × (ConfigValue X × P)),
      z ∈ liftStrata (⟨fam, φ⟩ : StructuredFamily (fieldStructure (classType X P)) m K a) β ↔
        (z.1, (z.2.1, c z.2.2)) ∈
          liftStrata (⟨fam, ψ⟩ : StructuredFamily (fieldStructure (classType X Q)) m K a) β :=
    fun β z ↦ by
      rw [mem_liftStrata_pointMap_iff (c := fun _ ↦ ⇑c) (fun _ ↦ hc) hv β]
      exact ⟨fun hz ↦ ⟨z.2.2, rfl, hz⟩, fun ⟨u, hu, hz⟩ ↦ by obtain rfl := hinj hu; exact hz⟩
  have hmk : ∀ {p : fam.total} {v : ConfigValue X} {u : P}, φ.value p = classMk v u →
      ψ.value p = classMk v (c u) := fun he ↦ (congrArg (mapClassFun c hc) he :)
  intro β
  refine ⟨fun p hp ↦ ?_, fun p hp v u he y hy hfold ↦ ?_, fun p hp ↦ ?_,
    fun p hp v u he hpos ↦ (hσ β).frame p hp v (c u) (hmk he) hpos, fun i q₀ hq₀ ↦ ?_⟩
  · exact classCodim_mapClassFun hc (φ.value p) ▸ (hσ β).standIn p hp
  · obtain ⟨h', he'⟩ := (hσ β).invariant p hp v (c u) (hmk he) y hy hfold
    exact ⟨h', mapClassFun_injective hc hinj he'⟩
  · intro q hq
    exact (hσ β).support p hp q (by
      have e : classCodim (ψ.value p) = classCodim (φ.value p) := classCodim_mapClassFun hc _
      exact fun h ↦ hq (e ▸ h))
  · obtain ⟨O, hO, hq, r, hr, hiff⟩ := (hσ β).collar i q₀ hq₀
    refine ⟨O, hO, hq, r, hr, fun z hzO hzi hzr ↦ ?_⟩
    refine ((hlift β z).trans (hiff (z.1, (z.2.1, c z.2.2)) hzO hzi hzr)).trans ?_
    have e : classSlice (⟨fam, ψ⟩ : StructuredFamily (fieldStructure (classType X Q)) m K a) β
          (c z.2.2) =
        classSlice (⟨fam, φ⟩ : StructuredFamily (fieldStructure (classType X P)) m K a) β z.2.2 :=
      Set.ext fun w ↦ (hlift β (w.1, (w.2, z.2.2))).symm
    exact Iff.of_eq (congrArg (fun S ↦ (z.1, z.2.1) ∈ coneSet i S) e)

end Move

/-! ### Homotopies -/

section Homotopy

/-- An equivariant map carries class configurations to class configurations. -/
theorem mapsInto_classConfigSub (c : C(P, Q))
    (hc : ∀ (g : Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) u, c (g • u) = g • c u) :
    Local.Sub.MapsInto (fieldBordMap (mapClass c hc) (isAdmissible_mapClass c hc))
      (classConfigSub X P) (classConfigSub X Q) := fun {_ _} _ hσ ↦
  IsClassConfig.of_pointMap (c := fun _ ↦ ⇑c) (fun _ ↦ hc) (fun _ ↦ rfl) hσ

/-- An equivariant map carries class configurations without wall to such configurations. -/
theorem mapsInto_classLowerSub (c : C(P, Q))
    (hc : ∀ (g : Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) u, c (g • u) = g • c u) :
    Local.Sub.MapsInto (fieldBordMap (mapClass c hc) (isAdmissible_mapClass c hc))
      (classLowerSub X P) (classLowerSub X Q) := fun {_ _} z hz ↦
  ⟨mapsInto_classConfigSub c hc z hz.1, fun p ↦
    (classCodim_mapClassFun hc _).trans_le (hz.2 p)⟩

variable [ContinuousConstSMul (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) P]
  (L : C(unitInterval × P, Q))
  (hL : ∀ t (g : Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) u, L (t, g • u) = g • L (t, u))

/-- All members of a family of maps of classes keep the admissible ones. -/
theorem isAdmissible_mapClassFamily (t : unitInterval) (W : Submodule ℝ (Canon.Bordism.Ambient n))
    (x : (classType X P).Value) (_ : (classType X P).IsAdmissible W x) :
    (classType X Q).IsAdmissible W (atTime (mapClassFamily L hL) t x) :=
  trivial

/-- An equivariant homotopy keeps class configurations at every time. -/
theorem deformsInto_classConfigSub :
    DeformsInto (mapClassFamily (X := X) L hL) (isAdmissible_mapClassFamily L hL)
      (classConfigSub X P) (classConfigSub X Q) := fun {_ _} _ u hσ ↦
  IsClassConfig.of_pointMap (c := fun s p ↦ L (u s, p)) (fun s ↦ hL (u s)) (fun _ ↦ rfl) hσ

/-- An equivariant homotopy keeps class configurations without wall at every time. -/
theorem deformsInto_classLowerSub :
    DeformsInto (mapClassFamily (X := X) L hL) (isAdmissible_mapClassFamily L hL)
      (classLowerSub X P) (classLowerSub X Q) := fun {_ _} z u hz ↦
  ⟨deformsInto_classConfigSub L hL z u hz.1, fun p ↦
    (classCodim_mapClassFun (c := fun q ↦ L (u p.1.2, q)) (hL (u p.1.2)) (value z p)).trans_le
      (hz.2 p)⟩

end Homotopy

end CobordismSingularities.Collar
