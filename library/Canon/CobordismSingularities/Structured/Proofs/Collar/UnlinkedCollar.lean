import Canon.CobordismLow.Structured.Proofs.Opens.Embed
import Canon.CobordismSingularities.Proofs.Excision.ConfigStrata
import Canon.CobordismSingularities.Structured.Proofs.Collar.EmptyLinkDatum
import Canon.CobordismSingularities.Structured.Proofs.Collar.LinkedFrames
import Canon.CobordismSingularities.Structured.Proofs.Collar.TopStratum
import Canon.CobordismSingularities.Structured.Proofs.Excision.AllowedClasses
import Canon.CobordismSingularities.Structured.Proofs.Excision.BandSub

/-!
# Collar families over frames with empty links

Over a frame whose link is empty a collar family has the deepest stratum only: no point lies in
a product and the walls are empty.  So the collar families all whose points are such points of
the deepest stratum are the wall classes over such frames, a value being sent to the class of its
vectors and its frame.

## Main definitions

* `CobordismSingularities.Collar.collarOfWall X`: a class as a value of collar families.
* `CobordismSingularities.Collar.unlinkedWallSub X`, `unlinkedCollarSub X`: the two subdiagrams.

## Main results

* `CobordismSingularities.Collar.mapsInto_collarOfWall`: wall classes give collar families.
* `CobordismSingularities.Collar.exists_wallClasses`: every such collar family comes from them.
* `CobordismSingularities.Collar.eq_of_collarOfWall_eq`: and from one class only.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism
open CobordismLow.Opens (fieldBord value valueSub fieldBordMap mapValue)
open CobordismSingularities.Structured.Excision (ConfigShape StratumRep StratumValue mkValue
  mkValue_eq_iff Rep padSMul rotWalls collarType collarSub forgetCollar IsWalls IsRegularWalls
  TopDatum exists_mkValue)

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

variable {n k : ℕ} (X : ConfigShape n (k + 1))

/-- A value of the top stratum of the point with given vectors. -/
def topValue (v : Fin n → Ambient n) : Excision.ConfigValue (unlinkedShape (pointShape n k)) :=
  (WithTopology.toTopology ⊥ ⟨(Fin.last k).succ, wallLabel n k⟩, v)

/-- A value on the top stratum is that of its vectors. -/
theorem topValue_snd (v : Excision.ConfigValue (unlinkedShape (pointShape n k)))
    (h : k < Excision.codim v) : topValue v.2 = v := by
  refine Prod.ext (congrArg (WithTopology.toTopology ⊥) ?_) rfl
  obtain ⟨⟨⟨j, ⟨hj⟩⟩⟩, w⟩ := v
  replace h : k < (j : ℕ) := h
  obtain rfl : j = (Fin.last k).succ := Fin.ext (by
    have := j.isLt
    simp only [Fin.val_succ, Fin.val_last]
    omega)
  rfl

variable {X} in
/-- The deepest representative of vectors and a frame without walls. -/
def wallRep (v : Fin n → Ambient n) (u : X.Frame (Fin.last k).succ) :
    StratumRep X (Fin.last k).succ :=
  ⟨u, v, fun _ ↦ ∅⟩

variable {X} in
/-- Rotated vectors and frame give the rotated representative. -/
theorem wallRep_pointRotate (g : Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)
    (v : Excision.ConfigValue (unlinkedShape (pointShape n k))) (u : X.Frame (Fin.last k).succ) :
    wallRep (pointRotate g v).2 (g • u) =
      (show Matrix.orthogonalGroup (Fin (n - ((Fin.last k).succ : ℕ))) ℝ from g) •
        wallRep v.2 u := by
  refine Rep.ext rfl (funext fun q ↦ ?_) (funext fun j ↦ ?_)
  · exact pointRotate_snd_apply g v q
  · exact (eq_empty_of_forall_notMem fun _ h ↦ h).symm

/-- **A class as a value of collar families**: the value of its vectors and frame, without walls
and with nothing recorded. -/
def collarOfWall : C((classType (unlinkedShape (pointShape n k))
    (X.Frame (Fin.last k).succ)).Value, (collarType X).Value) where
  toFun := Quotient.lift (fun x ↦ (mkValue (Fin.last k).succ (wallRep x.1.2 x.2), ⟨none⟩))
    fun x y ⟨g, h₁, h₂⟩ ↦ Prod.ext (by
      rw [← h₁, ← h₂, wallRep_pointRotate]
      exact (mkValue_eq_iff.2
        ⟨show Matrix.orthogonalGroup (Fin (n - ((Fin.last k).succ : ℕ))) ℝ from g, rfl⟩).symm) rfl
  continuous_toFun := by
    refine Continuous.quotient_lift (Continuous.prodMk ?_ continuous_const) _
    exact continuous_sigmaMk.comp (continuous_quotient_mk'.comp
      (Rep.continuous_iff.2 ⟨continuous_snd, continuous_snd.comp continuous_fst⟩))

/-- A class of the top stratum over a frame with empty link. -/
def IsUnlinkedClass : (classType (unlinkedShape (pointShape n k))
    (X.Frame (Fin.last k).succ)).Value → Prop :=
  Quotient.lift (fun x ↦ k < Excision.codim x.1 ∧ ¬ IsLinked X x.2) fun x y ⟨g, h₁, h₂⟩ ↦ by
    rw [← h₁, ← h₂, codim_pointRotate, isLinked_smul_iff]

/-- A value of the deepest stratum over a frame with empty link. -/
def IsUnlinkedValue (v : (collarType X).Value) : Prop :=
  ∃ r, v.1 = mkValue (Fin.last k).succ r ∧ ¬ IsLinked X r.frame

/-- The wall classes over frames with empty links. -/
def unlinkedWallSub : Local.Sub
    (fieldBord (classType (unlinkedShape (pointShape n k)) (X.Frame (Fin.last k).succ))) :=
  Local.Sub.inter (classWallSub (pointShape n k) (X.Frame (Fin.last k).succ))
    (valueSub _ (IsUnlinkedClass X))

/-- The collar families of points of the deepest stratum over frames with empty links. -/
def unlinkedCollarSub : Local.Sub (fieldBord (collarType X)) :=
  Local.Sub.inter (collarSub X) (valueSub (collarType X) (IsUnlinkedValue X))

/-- The class of a deepest representative. -/
def wallClass : C(StratumValue X (Fin.last k).succ,
    (classType (unlinkedShape (pointShape n k)) (X.Frame (Fin.last k).succ)).Value) where
  toFun := Quotient.lift (fun r ↦ classMk (topValue r.vec) r.frame) fun r r' ⟨g, hg⟩ ↦ by
    subst hg
    refine Eq.trans ?_ (classMk_pointRotate g (topValue r'.vec) r'.frame)
    refine congrArg (classMk · _) (Prod.ext rfl (funext fun q ↦ ?_))
    exact (pointRotate_snd_apply g (topValue r'.vec) q).symm
  continuous_toFun := Continuous.quotient_lift (continuous_classMk.comp
    (((continuous_const.prodMk Rep.continuous_frame_vec.snd)).prodMk
      Rep.continuous_frame_vec.fst)) _

variable {X}

/-- A class of the top stratum is that of its value. -/
theorem wallClass_collarOfWall (v : Excision.ConfigValue (unlinkedShape (pointShape n k)))
    (u : X.Frame (Fin.last k).succ) (h : k < Excision.codim v) :
    wallClass X (Quotient.mk _ (wallRep v.2 u)) = classMk v u :=
  congrArg (classMk · u) (topValue_snd v h)

/-- Classes of the top stratum with one value are equal. -/
theorem eq_of_collarOfWall_eq
    {c c' : (classType (unlinkedShape (pointShape n k)) (X.Frame (Fin.last k).succ)).Value}
    (hc : k < classCodim c) (hc' : k < classCodim c')
    (h : collarOfWall X c = collarOfWall X c') : c = c' := by
  obtain ⟨v, u, rfl⟩ := exists_classMk_eq c
  obtain ⟨v', u', rfl⟩ := exists_classMk_eq c'
  rw [← wallClass_collarOfWall v u hc, ← wallClass_collarOfWall v' u' hc']
  exact congrArg (wallClass X) (eq_of_heq (Sigma.mk.inj_iff.1 (congrArg Prod.fst h :)).2)

variable {m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}

/-- No walls are regular. -/
theorem isRegularWalls_of_forall_notMem {A P : Type} [TopologicalSpace A] [TopologicalSpace P]
    {S : Set (((A × P) × ((ℕ → ℝ) × Ambient n)) × ((ℕ → ℝ) × (ℕ → ℝ)))}
    (h : ∀ w, w ∉ S) : IsRegularWalls S :=
  ⟨⟨0, continuous_const.continuousOn, fun w hw ↦ (h w hw).elim⟩, fun w hw ↦ (h w hw).elim⟩

/-- **Wall classes over empty links are collar families.** -/
theorem mem_collarSub_of_wallClasses
    {σ : StructuredFamily (fieldStructure (classType (unlinkedShape (pointShape n k))
      (X.Frame (Fin.last k).succ))) m K a}
    (hσ : IsClassConfig σ) (hc : ∀ p, IsUnlinkedClass X (value σ p)) :
    let τ : StructuredFamily (fieldStructure (collarType X)) m K a :=
      mapValue (collarOfWall X) σ fun _ ↦ ⟨trivial, trivial⟩
    Structured.Excision.IsCollarFamily τ ∧ Structured.Excision.IsConfig (forgetCollar τ) := by
  intro τ
  have hval : ∀ (p : σ.family.total) (v u), value σ p = classMk v u →
      value (forgetCollar τ) p = mkValue (Fin.last k).succ (wallRep v.2 u) := fun p v u h ↦
    congrArg (fun c ↦ (collarOfWall X c).1) h
  have hrep : ∀ p : σ.family.total, ∃ v u, value σ p = classMk v u ∧
      Excision.codim v = k + 1 ∧ ¬ IsLinked X u := fun p ↦ by
    obtain ⟨v, u, h⟩ := exists_classMk_eq (value σ p)
    obtain ⟨h₁, h₂⟩ : k < Excision.codim v ∧ ¬ IsLinked X u :=
      (congrArg (IsUnlinkedClass X) h).mpr (hc p)
    exact ⟨v, u, h.symm, le_antisymm (Excision.codim_le v) h₁, h₂⟩
  have hcod : ∀ p : σ.family.total,
      Structured.Excision.codim (value (forgetCollar τ) p) = k + 1 := fun p ↦ by
    obtain ⟨v, u, h, -, -⟩ := hrep p
    rw [hval p v u h]
    rfl
  have hreps : ∀ (p : σ.family.total) (r : StratumRep X (Fin.last k).succ),
      value (forgetCollar τ) p = mkValue (Fin.last k).succ r →
        r.walls = (fun _ ↦ ∅) ∧ ¬ IsLinked X r.frame ∧
          ∃ v, value σ p = classMk v r.frame ∧ Excision.codim v = k + 1 ∧ v.2 = r.vec := by
    intro p r hr
    obtain ⟨v, u, h, hk, hu⟩ := hrep p
    obtain ⟨g, hg⟩ := mkValue_eq_iff.1 (hr.symm.trans (hval p v u h))
    rw [← wallRep_pointRotate] at hg
    subst hg
    exact ⟨rfl, (isLinked_smul_iff X g u).not.2 hu, pointRotate g v,
      h.trans (classMk_pointRotate g v u).symm, hk, rfl⟩
  have hnone : ∀ p : σ.family.total, (value τ p).2.get = none := fun p ↦ by
    obtain ⟨v, u, h, -, -⟩ := hrep p
    exact congrArg (fun c ↦ (collarOfWall X c).2.get) h
  have htop : ∀ (p : σ.family.total) (i : Fin (k + 1)) r,
      value (forgetCollar τ) p = mkValue i.succ r → i = Fin.last k := by
    intro p i r hr
    have h : (i.succ : ℕ) = k + 1 := (congrArg Structured.Excision.codim hr).symm.trans (hcod p)
    exact Fin.ext (by simpa using h)
  refine ⟨⟨fun p h ↦ absurd (hcod p) (fun e ↦ by omega), fun p q h ↦ ?_, fun q₀ _ ↦ ?_,
    fun p _ ↦ hnone p, ?_,
    fun j ↦ isRegularWalls_of_forall_notMem fun _ ⟨hp, _, h, _⟩ ↦ ?_,
    fun i' q₀ _ ↦ ⟨univ, isOpen_univ, trivial, 1, one_pos, fun p _ r h ↦ ?_⟩⟩,
    fun β ↦ ⟨fun p hp ↦ ?_, fun p hp y hy hfold ↦ ?_, fun p hp ↦ ?_, fun p hp hpos j r hr ↦ ?_,
      fun p hp i r hr ↦ ?_, fun i j ↦ isRegularWalls_of_forall_notMem ?_, fun i i' q₀ _ ↦ ?_,
      fun i q₀ _ ↦ ⟨univ, isOpen_univ, trivial, 1, one_pos, fun z _ hzi _ ↦ ?_⟩⟩⟩
  · exact absurd (hcod p) (fun e ↦ by omega)
  · exact ⟨univ, isOpen_univ, trivial, 1, one_pos, fun p q _ h ↦
      absurd (hcod p) (fun e ↦ by omega)⟩
  · exact continuous_of_const fun p ↦ absurd (hnone p.1) p.2
  · exact Option.some_ne_none _ (h.symm.trans (hnone ⟨_, hp⟩))
  · exact absurd (h.symm.trans (hnone p)) (Option.some_ne_none _)
  · obtain ⟨v, u, h, hk, -⟩ := hrep p
    have := (hσ β).standIn p hp
    rw [h, classCodim_classMk, hk] at this
    rwa [hcod p]
  · obtain ⟨v, u, h, hk, -⟩ := hrep p
    obtain ⟨h', hv'⟩ := (hσ β).invariant p hp v u h y (by rwa [hk, ← hcod p])
      (by
        simp only [Structured.Excision.foldedCoord, hcod p] at hfold
        simpa only [Excision.foldedCoord, hk] using hfold)
    exact ⟨h', congrArg (fun c ↦ (collarOfWall X c).1) hv'⟩
  · obtain ⟨v, u, h, hk, -⟩ := hrep p
    have := (hσ β).support p hp
    rw [h, classCodim_classMk, hk] at this
    rwa [hcod p]
  · obtain rfl : j = (Fin.last k).succ := Fin.ext
      ((congrArg Structured.Excision.codim hr).symm.trans ((hcod p).trans (by simp)))
    obtain ⟨-, -, v, hv, hk, hvec⟩ := hreps p r hr
    obtain ⟨hli, hd⟩ := (hσ β).frame p hp v r.frame hv fun q hq ↦
      hpos q (by rw [hcod p]; rwa [hk] at hq)
    rw [← hvec]
    refine ⟨?_, fun d ↦ ⟨(hd d).1, fun hd' ↦ (hd d).2 (hk.symm ▸ hd')⟩,
      fun h ↦ absurd h (Nat.succ_ne_zero k)⟩
    exact hli.comp (Fin.cast (by rw [hk]; simp)) (Fin.cast_injective _)
  · obtain rfl := htop p i r hr
    obtain ⟨hw, hu, -⟩ := hreps p r hr
    have hno : ∀ {j : ℕ} {w}, w ∉ r.walls j := fun {j w} h ↦ (congrFun hw j).subset h
    exact ⟨⟨fun _ _ h ↦ (hno h).elim, fun _ _ h ↦ (hno h).elim,
      fun j e U ↦ iff_of_false (fun ⟨_, h⟩ ↦ hno h) fun ⟨_, h, _⟩ ↦ hu ⟨j, _, h⟩,
      fun j _ ↦ congrFun hw j, fun _ _ _ _ _ _ _ h ↦ (hno h).elim,
      fun _ _ _ _ _ _ h ↦ (hno h).elim, fun _ _ _ _ _ _ _ _ h ↦ (hno h).elim,
      fun _ _ h ↦ (hno h).elim⟩, fun _ _ _ _ _ _ h ↦ (hno h).elim⟩
  · rintro w ⟨h, r, hr, -, hw⟩
    obtain rfl := htop _ i r hr
    rw [(hreps _ r hr).1] at hw
    exact hw
  · refine ⟨univ, isOpen_univ, trivial, 1, one_pos, fun p hp _ r hr ↦ ?_⟩
    obtain rfl := htop p i r hr
    intro j _ e U pt V h
    rw [(hreps p r hr).1] at h
    exact h.elim
  · refine iff_of_false ?_ ?_
    · rintro ⟨p, hp, rfl⟩
      have h := hcod ⟨p, σ.family.mem_total_of_mem_part hp⟩
      have := i.isLt
      exact absurd (h.symm.trans_le hzi) (by omega)
    · rintro ⟨w, ⟨zS, ⟨p, hp, rfl⟩, r, hr, b, -, rfl⟩, j, e, r', hlink, -⟩
      obtain rfl := htop ⟨p, σ.family.mem_total_of_mem_part hp⟩ i r hr
      exact (hreps _ r hr).2.1 ⟨j, _, hlink⟩

/-- **Collar families over empty links come from wall classes.** -/
theorem exists_wallClasses
    {τ : StructuredFamily (fieldStructure (collarType X)) m K a}
    (hτ : Structured.Excision.IsCollarFamily τ)
    (hc : Structured.Excision.IsConfig (forgetCollar τ))
    (hv : ∀ p, IsUnlinkedValue X (value τ p)) :
    ∃ σ : StructuredFamily (fieldStructure (classType (unlinkedShape (pointShape n k))
        (X.Frame (Fin.last k).succ))) m K a,
      IsClassConfig σ ∧ (∀ p, IsUnlinkedClass X (value σ p)) ∧
        mapValue (collarOfWall X) σ (fun _ ↦ ⟨trivial, trivial⟩) = τ := by
  choose r hr hu using hv
  have hq : Continuous fun p : τ.family.total ↦
      (Quotient.mk _ (r p) : StratumValue X (Fin.last k).succ) := by
    refine (Topology.IsEmbedding.sigmaMk
      (σ := fun j ↦ StratumValue X j)).isInducing.continuous_iff.2 ?_
    exact ((τ.str : TangentField (collarType X) τ.family.total).continuous_value.fst).congr
      fun p ↦ hr p
  let σ : StructuredFamily (fieldStructure (classType (unlinkedShape (pointShape n k))
      (X.Frame (Fin.last k).succ))) m K a :=
    ⟨τ.family, ({ value := fun p ↦ wallClass X (Quotient.mk _ (r p))
                  continuous_value := (wallClass X).continuous.comp hq
                  isAdmissible := fun _ ↦ trivial } : TangentField _ τ.family.total)⟩
  have hwalls : ∀ p : τ.family.total, (r p).walls = fun _ ↦ ∅ := fun p ↦ by
    obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
    obtain ⟨hw, -⟩ := (hc β).walls p hβ (Fin.last k) (r p) (hr p)
    funext j
    refine eq_empty_of_forall_notMem fun w hw' ↦ ?_
    rcases lt_or_ge (Fin.last k : ℕ) j with hj | hj
    · exact (hw.empty j hj).subset hw'
    · obtain ⟨r', h, -⟩ := (hw.domain ⟨j, Nat.lt_succ_of_le hj⟩ w.1.1 w.1.2).1 ⟨w.2, hw'⟩
      exact hu p ⟨_, _, h⟩
  have hrep : ∀ p, wallRep (r p).vec (r p).frame = r p := fun p ↦
    Rep.ext rfl rfl (hwalls p).symm
  have hnone : ∀ p, (value τ p).2.get = none := fun p ↦ hτ.off p (Or.inl (by
    show k < Structured.Excision.codim (value τ p).1
    rw [hr p]
    exact Nat.lt_succ_self k))
  have hmap : ∀ p, collarOfWall X (value σ p) = value τ p := fun p ↦
    Prod.ext ((congrArg (mkValue _) (hrep p)).trans (hr p).symm)
      (congrArg TopDatum.mk (hnone p).symm)
  have hcod : ∀ p v u, value σ p = classMk v u → Excision.codim v = k + 1 := fun p v u h ↦
    (congrArg classCodim h).symm
  have hval : ∀ p v u, value σ p = classMk v u →
      value (forgetCollar τ) p = mkValue (Fin.last k).succ (wallRep v.2 u) := fun p v u h ↦
    (congrArg Prod.fst (hmap p)).symm.trans (congrArg (fun c ↦ (collarOfWall X c).1) h)
  have hcodτ : ∀ p, Structured.Excision.codim (value (forgetCollar τ) p) = k + 1 := fun p ↦ by
    show Structured.Excision.codim (value τ p).1 = k + 1
    rw [hr p]
    rfl
  refine ⟨σ, fun β ↦ ⟨fun p hp ↦ ?_, fun p hp v u h y hy hfold ↦ ?_, fun p hp ↦ ?_,
    fun p hp v u h hpos ↦ ?_,
    fun i q₀ _ ↦ ⟨univ, isOpen_univ, trivial, 1, one_pos, fun z _ hzi _ ↦ iff_of_false ?_ ?_⟩⟩,
    fun p ↦ ⟨Nat.lt_succ_self k, hu p⟩, StructuredFamily.eq_of_value_eq rfl fun p _ _ ↦ hmap _⟩
  · have := (hc β).standIn p hp
    rwa [hcodτ p] at this
  · rw [hcod p v u h] at hy
    obtain ⟨h', hv'⟩ := (hc β).invariant p hp y (by rwa [hcodτ p]) (by
      simp only [Structured.Excision.foldedCoord, hcodτ p]
      simpa only [Excision.foldedCoord, hcod p v u h] using hfold)
    obtain ⟨g, hg⟩ := mkValue_eq_iff.1
      (((hr ⟨_, τ.family.mem_total_of_mem_part h'⟩).symm.trans hv').trans (hr p))
    exact ⟨h', congrArg (wallClass X) (Quotient.sound ⟨g, hg⟩)⟩
  · have := (hc β).support p hp
    rwa [hcodτ p] at this
  · have hk := hcod p v u h
    have hpos' : ∀ q < k + 1 - Structured.Excision.codim (value (forgetCollar τ) p),
        0 ≤ Excision.coordPart n p.1.1.1 q := fun q hq ↦ hpos q (by rw [hk]; rwa [hcodτ p] at hq)
    obtain ⟨hli, hd, -⟩ := (hc β).frame p hp hpos' (Fin.last k).succ (wallRep v.2 u)
      (hval p v u h)
    have e : n - Excision.codim v = n - ((Fin.last k).succ : ℕ) := by rw [hk]; simp
    refine ⟨?_, fun d ↦ ⟨(hd d).1, fun hd' ↦ (hd d).2 (e ▸ hd')⟩⟩
    have := hli.comp (Fin.cast e) (Fin.cast_injective e)
    exact this
  · rintro ⟨p, hp, h, -⟩
    have := hcod ⟨p, τ.family.mem_total_of_mem_part hp⟩ _ _ h
    have := i.isLt
    omega
  · rw [coneSet_unlinkedShape]
    exact notMem_empty _

/-- Wall classes over empty links go to collar families over empty links. -/
theorem mapsInto_collarOfWall : Local.Sub.MapsInto
    (fieldBordMap (collarOfWall X) fun _ _ _ ↦ ⟨trivial, trivial⟩)
    (unlinkedWallSub X) (unlinkedCollarSub X) := by
  intro d L σ h
  refine ⟨mem_collarSub_of_wallClasses h.1.1 h.2, fun p ↦ ?_⟩
  obtain ⟨v, u, hv⟩ := exists_classMk_eq
    (value (σ : StructuredFamily (fieldStructure (classType (unlinkedShape (pointShape n k))
      (X.Frame (Fin.last k).succ))) _ _ L.unop) p)
  exact ⟨_, congrArg (fun c ↦ (collarOfWall X c).1) hv.symm,
    ((congrArg (IsUnlinkedClass X) hv).mpr (h.2 p)).2⟩

end CobordismSingularities.Collar
