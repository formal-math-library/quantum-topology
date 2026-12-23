import Canon.AlgebraicTopology.TQFT.CobordismHypothesis.Sanity
import Canon.AlgebraicTopology.SimplicialSpace.CompleteSegal

open CategoryTheory Limits Opposite Simplicial SimplexCategory

noncomputable section

/-- Segal's `Γ^op`, as in the module. -/
local notation "Γᵒᵖ" => InducedCategory Pointed fun l : ℕ => Pointed.of (none : Option (Fin l))

namespace CobordismHypothesisFurtherChecks

open CobordismHypothesisTerms.NatGammaModel

/-- The `m`-simplices `Fin (m + 1) → ℤ/2` of the nerve of `E(ℤ/2)`.
Witness: uncited. -/
abbrev V (m : ℕ) : Type := Fin (m + 1) → Fin 2

/-- Restriction commutes with the sum over the fibres of a pointed map. -/
theorem pushforward_comp_restrict {l l' m m' : ℕ} (φ : Option (Fin l) → Option (Fin l'))
    (a : ⦋m'⦌ ⟶ ⦋m⦌) (x : Fin l → V m) :
    pushforward φ (fun i => x i ∘ a.toOrderHom) = fun j => pushforward φ x j ∘ a.toOrderHom := by
  funext j t
  simp only [pushforward, Finset.sum_apply, Function.comp_apply, apply_ite (fun f : V m' => f t),
    apply_ite (fun f : V m => f (a.toOrderHom t)), Pi.zero_apply]

/-- The level `X⟨l⟩` of the Γ-object: `k ↦ N_k(E(ℤ/2))^l`, a discrete simplicial space.
Witness: uncited. -/
abbrev level (l : ℕ) : NFoldSimplicialObject 1 DeltaGenerated.{0} where
  obj k := pt (V (k 0).unop.len) l
  map f := ObjectProperty.homMk (TopCat.ofHom
    ⟨fun x i => x i ∘ (f 0).unop.toOrderHom, continuous_of_discreteTopology⟩)
  map_id _ := ObjectProperty.hom_ext _ (TopCat.hom_ext (ContinuousMap.ext fun _ => rfl))
  map_comp _ _ := ObjectProperty.hom_ext _ (TopCat.hom_ext (ContinuousMap.ext fun _ => rfl))

/-- The Γ-object `⟨l⟩ ↦ N(E(ℤ/2))^l`, Γ acting by sums over fibres.
Witness: uncited. -/
def gamma : Γᵒᵖ ⥤ NFoldSimplicialObject 1 DeltaGenerated.{0} where
  obj l := level l
  map {l l'} φ :=
    { app k := show pt (V (k 0).unop.len) l ⟶ pt (V (k 0).unop.len) l' from
        ptHom (pushforward φ.hom.toFun)
      naturality {k k'} f := ObjectProperty.hom_ext _ (TopCat.hom_ext (ContinuousMap.ext fun x =>
        pushforward_comp_restrict φ.hom.toFun (f 0).unop x)) }
  map_id l := by
    ext k : 2
    have h : pushforward (M := V (k 0).unop.len) (𝟙 l : l ⟶ l).hom.toFun = id :=
      funext fun m => pushforward_id m
    change ptHom _ = 𝟙 _
    rw [h]
    exact ptHom_id id fun _ => rfl
  map_comp {l l' l''} f g := by
    ext k : 2
    have h : pushforward (M := V (k 0).unop.len) (f ≫ g).hom.toFun =
        pushforward g.hom.toFun ∘ pushforward f.hom.toFun :=
      funext fun m => pushforward_comp f.hom.toFun g.hom.toFun g.hom.map_point m
    change ptHom _ = ptHom _ ≫ ptHom _
    rw [h, ptHom_comp]

/-- The simplicial space `[m] ↦ N_m(E(ℤ/2))^l`: `X⟨l⟩` read in its one simplicial direction.
Witness: uncited. -/
abbrev nerveSpace (l : ℕ) : SimplicialObject DeltaGenerated.{0} :=
  Functor.pi' (fun _ => 𝟭 SimplexCategoryᵒᵖ) ⋙ level l

/-- The inverse of the Segal map of `nerveSpace l`: a simplex is read off its vertices.
Witness: uncited. -/
def segalInv (l m : ℕ) : (nerveSpace l).segalTarget m ⟶ (nerveSpace l) _⦋m⦌ :=
  ObjectProperty.homMk (TopCat.ofHom
    ⟨fun z i t => ((Multiequalizer.ι ((nerveSpace l).spineIndex m) (Sum.inl t)).hom.hom z :
        Fin l → V 0) i 0,
      continuous_pi fun i => continuous_pi fun t => (continuous_apply (0 : Fin 1)).comp
        ((continuous_apply i).comp
          (Multiequalizer.ι ((nerveSpace l).spineIndex m) (Sum.inl t)).hom.hom.continuous)⟩)

/-- The strict Segal maps of `N(E(ℤ/2))^l` are isomorphisms. -/
theorem isIso_segalMap (l m : ℕ) : IsIso ((nerveSpace l).segalMap m) := by
  refine ⟨segalInv l m, ?_, ?_⟩
  · refine ObjectProperty.hom_ext _ (TopCat.hom_ext (ContinuousMap.ext fun x => ?_))
    funext i t
    have e : (nerveSpace l).segalMap m ≫
        Multiequalizer.ι ((nerveSpace l).spineIndex m) (Sum.inl t) =
          (nerveSpace l).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ t).op :=
      Multiequalizer.lift_ι _ _ _ _ _
    exact congrArg (fun φ => (φ.hom.hom x : Fin l → V 0) i 0) e
  · refine Multiequalizer.hom_ext _ _ _ fun a => ?_
    rw [Category.assoc, Category.id_comp]
    rcases a with t | e
    · have e' : (nerveSpace l).segalMap m ≫
          Multiequalizer.ι ((nerveSpace l).spineIndex m) (Sum.inl t) =
            (nerveSpace l).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ t).op :=
        Multiequalizer.lift_ι _ _ _ _ _
      rw [e']
      refine ObjectProperty.hom_ext _ (TopCat.hom_ext (ContinuousMap.ext fun z => ?_))
      funext i s
      obtain rfl := Fin.fin_one_eq_zero s
      rfl
    · have e' : (nerveSpace l).segalMap m ≫
          Multiequalizer.ι ((nerveSpace l).spineIndex m) (Sum.inr e) =
            (nerveSpace l).map (mkOfSucc e).op :=
        Multiequalizer.lift_ι _ _ _ _ _
      rw [e']
      have h₁ := Multiequalizer.condition ((nerveSpace l).spineIndex m) (Sum.inl e)
      have h₀ := Multiequalizer.condition ((nerveSpace l).spineIndex m) (Sum.inr e)
      refine ObjectProperty.hom_ext _ (TopCat.hom_ext (ContinuousMap.ext fun z => ?_))
      funext i s
      fin_cases s
      · exact (congrArg (fun φ => (φ.hom.hom z : Fin l → V 0) i 0) h₁).symm
      · exact (congrArg (fun φ => (φ.hom.hom z : Fin l → V 0) i 0) h₀).symm

/-- The symmetric monoidal (∞,1)-category `⟨l⟩ ↦ N(E(ℤ/2))^l`: the nerve of the contractible
groupoid on `ℤ/2 = Fin 2` (the walking isomorphism `J`), a special Γ-object in Segal spaces.
Its underlying `X⟨1⟩` is not complete (`exists_not_isComplete`).
See more: Schommer-Pries, Invertible topological field theories, §5.1.2, Definition 5.5, p. 33.
Catalogue: qt-def-symmetric-monoidal-n-category. -/
def nerveEZ2 : SpecialSegalGammaObject.{0} 1 where
  toGamma := gamma
  satisfiesStrictSegal l p k := by
    have hF : (fun j : Fin 1 => if j = p then 𝟭 SimplexCategoryᵒᵖ else
        (Functor.const SimplexCategoryᵒᵖ).obj (k j)) = fun _ => 𝟭 SimplexCategoryᵒᵖ :=
      funext fun j => if_pos (Subsingleton.elim j p)
    rw [hF]
    exact fun m => weakHomotopyEquivalences_of_isIso _ (isIso_segalMap l m)
  globular l p k := by
    have hF : (fun j : Fin 1 => if j < p then
        (Functor.const (Fin 1 → SimplexCategoryᵒᵖ)).obj (k j) else
        if j = p then (Functor.const (Fin 1 → SimplexCategoryᵒᵖ)).obj (op ⦋0⦌) else
          Pi.eval (fun _ => SimplexCategoryᵒᵖ) j) =
        fun _ => (Functor.const (Fin 1 → SimplexCategoryᵒᵖ)).obj (op ⦋0⦌) :=
      funext fun j => by
        obtain rfl := Subsingleton.elim j p
        rw [if_neg (lt_irrefl j), if_pos rfl]
    rw [hF]
    intro k'
    refine weakHomotopyEquivalences_of_isIso _ ?_
    change IsIso ((gamma.obj l).map (𝟙 _))
    rw [CategoryTheory.Functor.map_id]
    infer_instance
  special_zero k :=
    CategoryTheory.SpecialSegalGammaObject.weakHomotopyEquivalences_of_subsingleton
      (subsingleton_pt_zero (V (k 0).unop.len)) ⟨fun _ _ => rfl⟩ (ptZero _) _
  special l k := weakHomotopyEquivalences_of_isIso _ (isIso_collapseLift (V (k 0).unop.len) l)

/-- The underlying simplicial space `X⟨1⟩ = N(E(ℤ/2))` of `nerveEZ2`, in `TopCat`.
Witness: uncited. -/
abbrev underlying : SimplicialObject TopCat.{0} :=
  Functor.pi' (fun _ => 𝟭 SimplexCategoryᵒᵖ) ⋙ nerveEZ2.toGamma.obj (1 : ℕ) ⋙
    DeltaGenerated.deltaGeneratedToTop

/-- Two simplices of `underlying` with the same vertices are equal. -/
theorem underlying_ext {m : ℕ} {a b : underlying _⦋m⦌}
    (h : ∀ t, (a : Fin 1 → V m) 0 t = (b : Fin 1 → V m) 0 t) : a = b :=
  funext fun i => by
    obtain rfl := Fin.fin_one_eq_zero i
    exact funext h

/-- The object `0` of `E(ℤ/2)`.
Witness: uncited. -/
def obj₀ : underlying _⦋0⦌ := show Fin 1 → V 0 from fun _ _ => 0

/-- The object `1` of `E(ℤ/2)`.
Witness: uncited. -/
def obj₁ : underlying _⦋0⦌ := show Fin 1 → V 0 from fun _ _ => 1

/-- The 2-simplex `0 → 1 → 0` of `N(E(ℤ/2))`.
Witness: uncited. -/
def simplex₀₁₀ : underlying _⦋2⦌ := show Fin 1 → V 2 from fun _ => ![0, 1, 0]

/-- The 2-simplex `1 → 0 → 1` of `N(E(ℤ/2))`.
Witness: uncited. -/
def simplex₁₀₁ : underlying _⦋2⦌ := show Fin 1 → V 2 from fun _ => ![1, 0, 1]

/-- The point `(v, constant path)` of the mapping space `Map(x, y)` of an edge `v : x → y`.
Witness: uncited. -/
def mapPt {x y : underlying _⦋0⦌} (v : underlying _⦋1⦌)
    (hv : (underlying.δ 1 v, underlying.δ 0 v) = (x, y)) : underlying.MappingSpace x y :=
  ⟨(ContinuousMap.const _ (x, y), (v, PUnit.unit)), hv.symm, rfl⟩

/-- `mapPt v` represents the class of `v`. -/
theorem isClassOf_mapPt {x y : underlying _⦋0⦌} (v : underlying _⦋1⦌)
    (hv : (underlying.δ 1 v, underlying.δ 0 v) = (x, y)) :
    underlying.IsClassOf v (ZerothHomotopy.mk (mapPt v hv)) :=
  ⟨hv, congrArg ZerothHomotopy.mk (Subtype.ext (Prod.ext (ContinuousMap.ext fun _ => hv) rfl))⟩

/-- Equal edges give the same class. -/
theorem mk_mapPt_eq {x y : underlying _⦋0⦌} {v w : underlying _⦋1⦌}
    (hv : (underlying.δ 1 v, underlying.δ 0 v) = (x, y))
    (hw : (underlying.δ 1 w, underlying.δ 0 w) = (x, y)) (e : v = w) :
    ZerothHomotopy.mk (mapPt v hv) = ZerothHomotopy.mk (mapPt w hw) := by
  subst e
  rfl

/-- The edge `0 → 1` of `N(E(ℤ/2))`, the face `d₂` of `0 → 1 → 0`. -/
theorem ends_edge₀₁ : (underlying.δ 1 (underlying.δ 2 simplex₀₁₀),
    underlying.δ 0 (underlying.δ 2 simplex₀₁₀)) = (obj₀, obj₁) :=
  Prod.ext (underlying_ext fun t => by fin_cases t; rfl)
    (underlying_ext fun t => by fin_cases t; rfl)

/-- The edge `1 → 0`, the face `d₀` of `0 → 1 → 0`. -/
theorem ends_edge₁₀ : (underlying.δ 1 (underlying.δ 0 simplex₀₁₀),
    underlying.δ 0 (underlying.δ 0 simplex₀₁₀)) = (obj₁, obj₀) :=
  Prod.ext (underlying_ext fun t => by fin_cases t; rfl)
    (underlying_ext fun t => by fin_cases t; rfl)

/-- The ends of a degenerate edge. -/
theorem ends_σ (x : underlying _⦋0⦌) :
    (underlying.δ 1 (underlying.σ 0 x), underlying.δ 0 (underlying.σ 0 x)) = (x, x) :=
  Prod.ext (underlying_ext fun t => by fin_cases t; rfl)
    (underlying_ext fun t => by fin_cases t; rfl)

/-- The ends of the face `d₁` of `0 → 1 → 0`. -/
theorem ends_d₁₀₁₀ : (underlying.δ 1 (underlying.δ 1 simplex₀₁₀),
    underlying.δ 0 (underlying.δ 1 simplex₀₁₀)) = (obj₀, obj₀) :=
  Prod.ext (underlying_ext fun t => by fin_cases t; rfl)
    (underlying_ext fun t => by fin_cases t; rfl)

/-- The ends of the face `d₂` of `1 → 0 → 1`. -/
theorem ends_d₂₁₀₁ : (underlying.δ 1 (underlying.δ 2 simplex₁₀₁),
    underlying.δ 0 (underlying.δ 2 simplex₁₀₁)) = (obj₁, obj₀) :=
  Prod.ext (underlying_ext fun t => by fin_cases t; rfl)
    (underlying_ext fun t => by fin_cases t; rfl)

/-- The ends of the face `d₀` of `1 → 0 → 1`. -/
theorem ends_d₀₁₀₁ : (underlying.δ 1 (underlying.δ 0 simplex₁₀₁),
    underlying.δ 0 (underlying.δ 0 simplex₁₀₁)) = (obj₀, obj₁) :=
  Prod.ext (underlying_ext fun t => by fin_cases t; rfl)
    (underlying_ext fun t => by fin_cases t; rfl)

/-- The ends of the face `d₁` of `1 → 0 → 1`. -/
theorem ends_d₁₁₀₁ : (underlying.δ 1 (underlying.δ 1 simplex₁₀₁),
    underlying.δ 0 (underlying.δ 1 simplex₁₀₁)) = (obj₁, obj₁) :=
  Prod.ext (underlying_ext fun t => by fin_cases t; rfl)
    (underlying_ext fun t => by fin_cases t; rfl)

/-- The edge `0 → 1` of `N(E(ℤ/2))` is invertible in Lurie's sense: its inverse `1 → 0`, with
the 2-simplices `0 → 1 → 0` and `1 → 0 → 1` as witnesses. -/
theorem isInvertible_edge₀₁ : underlying.IsInvertible (underlying.δ 2 simplex₀₁₀) := by
  refine ⟨obj₀, obj₁, ZerothHomotopy.mk (mapPt _ ends_edge₀₁),
    ZerothHomotopy.mk (mapPt _ ends_edge₁₀), ZerothHomotopy.mk (mapPt _ (ends_σ obj₀)),
    ZerothHomotopy.mk (mapPt _ (ends_σ obj₁)), isClassOf_mapPt _ _, isClassOf_mapPt _ _,
    isClassOf_mapPt _ _, ?_, ?_⟩
  · refine ⟨simplex₀₁₀, mapPt _ ends_edge₀₁, mapPt _ ends_edge₁₀, mapPt _ ends_d₁₀₁₀, rfl, rfl,
      rfl, fun _ => ⟨rfl, rfl, rfl⟩, rfl, rfl, mk_mapPt_eq _ _ ?_⟩
    exact underlying_ext fun t => by fin_cases t <;> rfl
  · refine ⟨simplex₁₀₁, mapPt _ ends_d₂₁₀₁, mapPt _ ends_d₀₁₀₁, mapPt _ ends_d₁₁₀₁, rfl, rfl,
      rfl, fun _ => ⟨rfl, rfl, rfl⟩, mk_mapPt_eq _ _ ?_, mk_mapPt_eq _ _ ?_,
      mk_mapPt_eq _ _ ?_⟩
    · exact underlying_ext fun t => by fin_cases t <;> rfl
    · exact underlying_ext fun t => by fin_cases t <;> rfl
    · exact underlying_ext fun t => by fin_cases t <;> rfl

/-- The edge `0 → 1` is not degenerate: its two vertices differ. -/
theorem σ_ne_edge₀₁ (x : underlying _⦋0⦌) : underlying.σ 0 x ≠ underlying.δ 2 simplex₀₁₀ := by
  intro h
  have h₀ : (underlying.σ 0 x : Fin 1 → V 1) 0 0 = (underlying.σ 0 x : Fin 1 → V 1) 0 1 := rfl
  rw [h] at h₀
  change (0 : Fin 2) = 1 at h₀
  exact absurd h₀ (by decide)

/-- A symmetric monoidal (∞,1)-category whose underlying Segal space `X⟨1⟩` is not complete:
`⟨l⟩ ↦ N(E(ℤ/2))^l`. The edge `0 → 1` of `X⟨1⟩ = N(E(ℤ/2))` is invertible and is no
degenerate edge `s₀ x`, and `X⟨1⟩_1` is discrete, so `s₀ : X₀ → Z` misses a path component of
the space `Z` of invertible edges. So `SpecialSegalGammaObject` imposes no completeness.
See more: Schommer-Pries, Invertible topological field theories, §5.1.2, Definition 5.5, p. 33.
Catalogue: qt-def-symmetric-monoidal-n-category. -/
theorem exists_not_isComplete : ∃ S : SpecialSegalGammaObject.{0} 1,
    ¬ SimplicialObject.IsComplete (Functor.pi' (fun _ => 𝟭 SimplexCategoryᵒᵖ) ⋙
      S.toGamma.obj (1 : ℕ) ⋙ DeltaGenerated.deltaGeneratedToTop) := by
  refine ⟨nerveEZ2, fun ⟨h, hw⟩ => ?_⟩
  obtain ⟨a, ha⟩ := hw.1.2 (ZerothHomotopy.mk
    (⟨underlying.δ 2 simplex₀₁₀, isInvertible_edge₀₁⟩ : underlying.invertibles))
  obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective a
  have hj := (Quotient.exact ha).map
    (DeltaGenerated.coreflectorAdjunction.counit.app
      (TopCat.of underlying.invertibles)).hom.continuous
  have hj' : @Joined (Fin 1 → V 1) Pi.topologicalSpace (underlying.σ 0 x)
      (underlying.δ 2 simplex₀₁₀) :=
    hj.map continuous_subtype_val
  obtain ⟨γ⟩ := hj'
  have e := PreconnectedSpace.constant (Y := Fin 1 → V 1) inferInstance γ.continuous
    (x := 0) (y := 1)
  rw [γ.source, γ.target] at e
  exact σ_ne_edge₀₁ x e

end CobordismHypothesisFurtherChecks
