import Canon.Lemmas.CobordismProgram.SpectrumMaps.Strictification

/-!
# Evaluation of the strict spectrum is a trivial fibration

A family on the free spectrum at the level `n` is determined up to homotopy by its value at the
cell without coordinates: for a target with Kan levels the evaluation lifts against every
monomorphism, by extending one level at a time over the cylinder on an end.  So the strict map
from a spectrum with Kan levels to its strict spectrum is a weak equivalence at every level.

## Main definitions

* `CobordismProgram.evalLevel F n`: evaluation at the cell without coordinates.

## Main statements

* `CobordismProgram.isWeakEquivalence_evalLevel`
* `CobordismProgram.isWeakEquivalence_strictUnit`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat

namespace CobordismProgram

open CoherentSpectrumMap FreeSpectrum

variable (F : SSet.Spectrum.{u})

/-- Evaluation at the cell without coordinates. -/
noncomputable def evalLevel (n : ℕ) : strictLevel F n ⟶ F.X n where
  app k := ↾fun c : CoherentSpectrumMap (FreeSpectrum.obj n) F (SSet.stdSimplex.obj k.unop) =>
    (c.app n).app k (topCell n k)
  naturality k l θ := by
    refine ConcreteCategory.hom_ext _ _ fun c => ?_
    exact (congrArg (fun w => (CoherentSpectrumMap.app c n).app l (cell le_rfl w, _))
      (Cube.eq_empty (Cube.map θ (Cube.empty n k))).symm).trans
      (NatTrans.naturality_apply (CoherentSpectrumMap.app c n) θ (topCell n k))

/-- The strict map from a spectrum followed by evaluation is the identity. -/
theorem strictUnit_evalLevel (n : ℕ) : (strictUnit F).app n ≫ evalLevel F n = 𝟙 (F.X n) := by
  ext k x
  exact congrArg
    (fun f : CoherentSpectrumMap F F (SSet.stdSimplex.obj ⦋0⦌) => (f.app n).app k (x,
      (SSet.stdSimplex.isTerminalObj₀.from (SSet.stdSimplex.obj k.unop)).app k (genericSimplex k)))
    (source_strictUnit F)

namespace Evaluation

variable {F} {n : ℕ} {A B : SSet.{u}} (j : A ⟶ B)
  (a : CoherentSpectrumMap (FreeSpectrum.obj n) F A) (b : B ⟶ F.X n)

/-- Every simplex of a level below `n` of the free spectrum is the base point. -/
theorem eq_base_of_lt {q : ℕ} (hq : q < n) {k : SimplexCategoryᵒᵖ} (z : (level.{u} n q).obj k) :
    z = baseAt (FreeSpectrum.obj n) q k := by
  obtain ⟨_ | w⟩ := z
  · rfl
  · exact absurd w.2 (by omega)

/-- The conditions on the map of one level: base points, agreement with the given family and the
prescribed value at the cell without coordinates. -/
structure IsLevelMap (q : ℕ) (L : level n q ⊗ B ⟶ F.X q) : Prop where
  /-- The base point is kept. -/
  base : ∀ k (β : B.obj k), L.app k (baseAt (FreeSpectrum.obj n) q k, β) = baseAt F q k
  /-- The given family is extended. -/
  agree : ∀ k (z : (level n q).obj k) (α : A.obj k),
    L.app k (z, j.app k α) = (a.app q).app k (z, α)
  /-- The cell without coordinates takes the prescribed value. -/
  cell : ∀ (h : n = q) k (w : Cube.{u} n q k) (β : B.obj k),
    L.app k (FreeSpectrum.cell h.le w, β) = h ▸ b.app k β

/-- The conditions on the homotopy of one level. -/
structure IsHomotopy (q : ℕ) (L : level n q ⊗ B ⟶ F.X q)
    (H : ((level n q ⊗ B) ⊗ Δ[1]) ⊗ Δ[1] ⟶ F.X (q + 1)) : Prop where
  /-- The end `1`. -/
  one : ∀ k (z : (level n q).obj k) (β : B.obj k) e,
    H.app k (((z, β), e), intervalEnd 1 k) = (F.σ q).app k (L.app k (z, β), e)
  /-- The base point. -/
  point : ∀ k (β : B.obj k) e h,
    H.app k (((baseAt (FreeSpectrum.obj n) q k, β), e), h) = baseAt F (q + 1) k
  /-- The ends of the suspension coordinate. -/
  boundary : ∀ k (z : (level n q).obj k) (β : B.obj k) e h,
    e ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj k →
      H.app k (((z, β), e), h) = baseAt F (q + 1) k
  /-- The given family is extended. -/
  agree : ∀ k (z : (level n q).obj k) (α : A.obj k) e h,
    H.app k (((z, j.app k α), e), h) = (a.homotopy q).app k (((z, α), e), h)

/-- The level `n`: the prescribed value. -/
theorem exists_levelMap_self
    (hb : ∀ k (α : A.obj k),
      b.app k (j.app k α) = (a.app n).app k (FreeSpectrum.cell le_rfl (Cube.empty n k), α)) :
    ∃ L, IsLevelMap j a b n L := by
  refine ⟨{ app := fun k => ↾fun p : (level.{u} n n).obj k × B.obj k =>
              Quot.lift (fun s => s.elim (baseAt F n k) fun _ => b.app k p.2) ?_ p.1
            naturality := ?_ }, fun k β => rfl, fun k z α => ?_, fun h k w β => rfl⟩
  · rintro _ _ ⟨rfl, w, rfl, i, -⟩
    exact absurd i.2 (by omega)
  · intro k l θ
    refine ConcreteCategory.hom_ext _ _ fun p => ?_
    obtain ⟨⟨_ | w⟩, β⟩ := p
    · exact NatTrans.naturality_apply (F.base n) θ PUnit.unit
    · exact NatTrans.naturality_apply b θ β
  · obtain ⟨_ | w⟩ := z
    · exact (app_base_apply a n k α).symm
    · exact (hb k α).trans (congrArg (fun v => (a.app n).app k (FreeSpectrum.cell le_rfl v, α))
        (Cube.eq_empty w.1).symm)

/-- The levels below `n`: the base point. -/
theorem isLevelMap_base_of_lt {q : ℕ} (hq : q < n) :
    IsLevelMap j a b q (toUnit _ ≫ F.base q) :=
  ⟨fun _ _ => rfl, fun k z α => ((congrArg (fun z => (a.app q).app k (z, α))
    (eq_base_of_lt hq z)).trans (app_base_apply a q k α)).symm, fun h => absurd h (by omega)⟩

/-- The homotopies below `n`: the base point. -/
theorem isHomotopy_base_of_lt {q : ℕ} (hq : q < n) {L : level n q ⊗ B ⟶ F.X q}
    (hL : IsLevelMap j a b q L) : IsHomotopy j a q L (toUnit _ ≫ F.base (q + 1)) :=
  ⟨fun k z β e => ((congrArg (fun y => (F.σ q).app k (y, e))
      ((congrArg (fun z => L.app k (z, β)) (eq_base_of_lt hq z)).trans (hL.base k β))).trans
        (σ_base_apply F q k e)).symm,
    fun _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl,
    fun k z α e h => ((congrArg (fun z => (a.homotopy q).app k (((z, α), e), h))
      (eq_base_of_lt hq z)).trans (homotopy_base_apply a q k α e h)).symm⟩

/-- The prescribed values of a homotopy. -/
inductive Prescribed (q : ℕ) (L : level n q ⊗ B ⟶ F.X q) (k : SimplexCategoryᵒᵖ) :
    (((level n q ⊗ B) ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u}).obj k → (F.X (q + 1)).obj k → Prop
  /-- Prescribed: the base point. -/
  | point (β : B.obj k) (e h : (Δ[1] : SSet.{u}).obj k) :
      Prescribed q L k (((baseAt (FreeSpectrum.obj n) q k, β), e), h) (baseAt F (q + 1) k)
  /-- Prescribed: the ends of the suspension coordinate. -/
  | side (z : (level n q).obj k) (β : B.obj k) (e h : (Δ[1] : SSet.{u}).obj k)
      (he : e ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj k) :
      Prescribed q L k (((z, β), e), h) (baseAt F (q + 1) k)
  /-- Prescribed: the given family. -/
  | given (z : (level n q).obj k) (α : A.obj k) (e h : (Δ[1] : SSet.{u}).obj k) :
      Prescribed q L k (((z, j.app k α), e), h) ((a.homotopy q).app k (((z, α), e), h))
  /-- Prescribed: the level followed by the suspension. -/
  | one (z : (level n q).obj k) (β : B.obj k) (e : (Δ[1] : SSet.{u}).obj k) :
      Prescribed q L k (((z, β), e), intervalEnd 1 k) ((F.σ q).app k (L.app k (z, β), e))

variable {j a b}

/-- The prescribed values agree. -/
theorem prescribed_unique [Mono j] {q : ℕ} {L : level n q ⊗ B ⟶ F.X q}
    (hL : IsLevelMap j a b q L) (k : SimplexCategoryᵒᵖ)
    (p : (((level n q ⊗ B) ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u}).obj k) (y y' : (F.X (q + 1)).obj k)
    (h : Prescribed j a q L k p y) (h' : Prescribed j a q L k p y') : y = y' := by
  have hj' := (mono_iff_injective (j.app k)).1 inferInstance
  obtain ⟨⟨⟨z, β⟩, e⟩, t⟩ := p
  let canon : (F.X (q + 1)).obj k → Prop := fun v =>
    (z = baseAt (FreeSpectrum.obj n) q k → v = baseAt F (q + 1) k) ∧
    (e ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj k → v = baseAt F (q + 1) k) ∧
    (∀ α, j.app k α = β → v = (a.homotopy q).app k (((z, α), e), t)) ∧
    (t = intervalEnd 1 k → v = (F.σ q).app k (L.app k (z, β), e))
  have key : ∀ v, Prescribed j a q L k (((z, β), e), t) v → canon v := by
    intro v hv
    cases hv with
    | point =>
      refine ⟨fun _ => rfl, fun _ => rfl, fun α _ => (homotopy_base_apply a q k α e t).symm,
        fun _ => ?_⟩
      rw [hL.base, σ_base_apply]
    | side _ _ _ _ he =>
      exact ⟨fun _ => rfl, fun _ => rfl, fun α _ => (homotopy_boundary_apply a q k z α he t).symm,
        fun _ => (σ_boundary_apply F q k _ he).symm⟩
    | given _ α =>
      refine ⟨fun hz => ?_, fun he => homotopy_boundary_apply a q k z α he t,
        fun α' hα => by rw [hj' hα], fun ht => ?_⟩
      · subst hz
        exact homotopy_base_apply a q k α e t
      · subst ht
        rw [hL.agree]
        exact homotopy_one_apply a q k z α e
    | one =>
      refine ⟨fun hz => ?_, fun he => σ_boundary_apply F q k _ he, fun α hα => ?_, fun _ => rfl⟩
      · subst hz
        rw [hL.base, σ_base_apply]
      · subst hα
        rw [hL.agree]
        exact (homotopy_one_apply a q k z α e).symm
  obtain ⟨k₁, k₂, k₃, k₄⟩ := key y h
  cases h' with
  | point => exact k₁ rfl
  | side _ _ _ _ he => exact k₂ he
  | given _ α => exact k₃ α rfl
  | one => exact k₄ rfl

/-- The prescribed values are natural. -/
theorem prescribed_map {q : ℕ} {L : level n q ⊗ B ⟶ F.X q} {k l : SimplexCategoryᵒᵖ} (θ : k ⟶ l)
    (p : (((level n q ⊗ B) ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u}).obj k) (y : (F.X (q + 1)).obj k)
    (h : Prescribed j a q L k p y) :
    Prescribed j a q L l ((((level n q ⊗ B) ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u}).map θ p)
      ((F.X (q + 1)).map θ y) := by
  cases h with
  | point β e t =>
    rw [← NatTrans.naturality_apply (F.base (q + 1)) θ PUnit.unit]
    exact .point _ _ _
  | side z β e t he =>
    rw [← NatTrans.naturality_apply (F.base (q + 1)) θ PUnit.unit]
    exact .side _ _ _ _ ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map θ he)
  | given z α e t =>
    show Prescribed j a q L l ((((level n q).map θ z, B.map θ (j.app k α)),
      (Δ[1] : SSet.{u}).map θ e), (Δ[1] : SSet.{u}).map θ t) _
    rw [← NatTrans.naturality_apply j θ α, ← NatTrans.naturality_apply (a.homotopy q) θ
      ((((z, α), e), t) :
        ((((FreeSpectrum.obj n).X q ⊗ A) ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u}).obj k)]
    exact .given _ _ _ _
  | one z β e =>
    rw [← NatTrans.naturality_apply (F.σ q) θ
      ((L.app k (z, β), e) : (F.X q ⊗ Δ[1] : SSet.{u}).obj k)]
    show Prescribed j a q L l ((((level n q).map θ z, B.map θ β), (Δ[1] : SSet.{u}).map θ e),
      intervalEnd 1 l) ((F.σ q).app l ((F.X q).map θ (L.app k (z, β)), (Δ[1] : SSet.{u}).map θ e))
    rw [← NatTrans.naturality_apply L θ ((z, β) : (level n q ⊗ B : SSet.{u}).obj k)]
    exact .one _ _ _

/-- A simplex of the horn `Λ[1, 1]` is the end `1`. -/
theorem eq_intervalEnd_of_mem_horn {k : SimplexCategoryᵒᵖ} {t : (Δ[1] : SSet.{u}).obj k}
    (ht : t ∈ (Λ[1, 1] : (Δ[1] : SSet.{u}).Subcomplex).obj k) : t = intervalEnd 1 k := by
  refine SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun i => ?_)))
  by_contra hi
  refine ht (Set.eq_univ_of_forall fun c => ?_)
  have h2 : ∀ z : Fin 2, z = 1 ∨ z = 0 := by decide
  rcases h2 c with h | h
  · exact Or.inr h
  · refine Or.inl ⟨i, ?_⟩
    rcases h2 (SSet.stdSimplex.asOrderHom t i) with h' | h'
    · exact absurd h' hi
    · exact h'.trans h.symm

/-- The end `1` lies in the horn `Λ[1, 1]`. -/
theorem intervalEnd_mem_horn (k : SimplexCategoryᵒᵖ) :
    intervalEnd.{u} 1 k ∈ (Λ[1, 1] : (Δ[1] : SSet.{u}).Subcomplex).obj k := fun h => by
  rcases (Set.eq_univ_iff_forall.1 h) 0 with ⟨i, hi⟩ | h
  · exact absurd ((show (1 : Fin 2) = 0 from hi)) (by decide)
  · exact absurd (show (0 : Fin 2) = 1 from h) (by decide)

/-- The homotopy of one level exists. -/
theorem exists_homotopy [Mono j] (hF : ∀ m, SSet.KanComplex (F.X m)) {q : ℕ}
    {L : level n q ⊗ B ⟶ F.X q} (hL : IsLevelMap j a b q L) :
    ∃ H, IsHomotopy j a q L H := by
  have := hF (q + 1)
  let S : ((level n q ⊗ B) ⊗ Δ[1] : SSet.{u}).Subcomplex :=
    ((SSet.Subcomplex.range ((FreeSpectrum.obj n).base q)).unionProd
      (SSet.Subcomplex.range j)).unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  have hS : IsWeakEquivalence
      (S.unionProd (Λ[1, 1] : (Δ[1] : SSet.{u}).Subcomplex)).ι :=
    Extension.isWeakEquivalence_unionProd_right S
      (coherentMapsSpace.isWeakEquivalence_horn_ι (n := 0) 1)
  have mem : ∀ k (p : (((level n q ⊗ B) ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u}).obj k) y,
      Prescribed j a q L k p y →
        p ∈ (S.unionProd (Λ[1, 1] : (Δ[1] : SSet.{u}).Subcomplex)).obj k := fun k p y h => by
    refine (SSet.Subcomplex.mem_unionProd_iff _ _ _).2 ?_
    cases h with
    | point β e t =>
      exact Or.inr ((SSet.Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr
        ((SSet.Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr ⟨PUnit.unit, rfl⟩))))
    | side z β e t he =>
      exact Or.inr ((SSet.Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl he))
    | given z α e t =>
      exact Or.inr ((SSet.Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr
        ((SSet.Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl ⟨α, rfl⟩))))
    | one z β e => exact Or.inl (intervalEnd_mem_horn k)
  obtain ⟨H, hH⟩ := CoherentSpectrumMap.exists_extension_rel hS (Prescribed j a q L)
    (prescribed_unique hL) (fun θ p y h => prescribed_map θ p y h) fun k p hp => by
      obtain ⟨⟨⟨z, β⟩, e⟩, t⟩ := p
      rcases (SSet.Subcomplex.mem_unionProd_iff _ _ _).1 hp with h | h
      · obtain rfl := eq_intervalEnd_of_mem_horn h
        exact ⟨_, .one z β e⟩
      rcases (SSet.Subcomplex.mem_unionProd_iff _ _ _).1 h with h | h
      · exact ⟨_, .side z β e t h⟩
      rcases (SSet.Subcomplex.mem_unionProd_iff _ _ _).1 h with ⟨α, hα⟩ | ⟨⟨⟩, hz⟩
      · exact ⟨_, hα ▸ Prescribed.given z α e t⟩
      · obtain rfl : baseAt (FreeSpectrum.obj n) q k = z := hz
        exact ⟨_, .point β e t⟩
  have hH' : ∀ k p y, Prescribed j a q L k p y → H.app k p = y :=
    fun k p y h => hH k p y (mem k p y h) h
  exact ⟨H, fun k z β e => hH' k _ _ (.one z β e), fun k β e h => hH' k _ _ (.point β e h),
    fun k z β e h he => hH' k _ _ (.side z β e h he),
    fun k z α e h => hH' k _ _ (.given z α e h)⟩

/-- The next level from a homotopy. -/
theorem exists_levelMap_succ {q : ℕ} (hq : n ≤ q) {L : level n q ⊗ B ⟶ F.X q}
    {H : ((level n q ⊗ B) ⊗ Δ[1]) ⊗ Δ[1] ⟶ F.X (q + 1)} (hH : IsHomotopy j a q L H) :
    ∃ L', IsLevelMap j a b (q + 1) L' ∧ ∀ k (z : (level n q).obj k) (β : B.obj k) e,
      H.app k (((z, β), e), intervalEnd 0 k) =
        L'.app k (((FreeSpectrum.obj n).σ q).app k (z, e), β) := by
  have hval : ∀ k (β : B.obj k) (w : Cube.{u} n (q + 1) k), IsBoundary w →
      H.app k (((FreeSpectrum.cell hq w.init, β), w ⟨q, hq, q.lt_succ_self⟩), intervalEnd 0 k) =
        baseAt F (q + 1) k := fun k β w ⟨i, hi⟩ => by
    by_cases hiq : i.1 = q
    · obtain rfl : i = ⟨q, hq, q.lt_succ_self⟩ := Subtype.ext hiq
      exact hH.boundary k _ β _ _ hi
    · rw [cell_eq_base hq (w := w.init) ⟨⟨i.1, i.2.1, by have := i.2.2; omega⟩, hi⟩]
      exact hH.point k β _ _
  refine ⟨{ app := fun k => ↾fun p : (level.{u} n (q + 1)).obj k × B.obj k =>
              Quot.lift (fun s => s.elim (baseAt F (q + 1) k) fun w =>
                H.app k (((FreeSpectrum.cell hq w.1.init, p.2), w.1 ⟨q, hq, q.lt_succ_self⟩),
                  intervalEnd 0 k)) ?_ p.1
            naturality := ?_ }, ⟨fun k β => rfl, fun k z α => ?_, fun h => absurd h (by omega)⟩,
          fun k z β e => ?_⟩
  · rintro _ _ ⟨rfl, w, rfl, hw⟩
    exact hval k p.2 w.1 hw
  · intro k l θ
    refine ConcreteCategory.hom_ext _ _ fun p => ?_
    obtain ⟨⟨_ | w⟩, β⟩ := p
    · exact NatTrans.naturality_apply (F.base (q + 1)) θ PUnit.unit
    · exact NatTrans.naturality_apply H θ
        ((((FreeSpectrum.cell hq w.1.init, β), w.1 ⟨q, hq, q.lt_succ_self⟩), intervalEnd 0 k) :
          (((level n q ⊗ B) ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u}).obj k)
  · obtain ⟨_ | w⟩ := z
    · exact (app_base_apply a (q + 1) k α).symm
    · refine (hH.agree k _ α _ _).trans ((homotopy_zero_apply a q k _ α _).trans ?_)
      refine congrArg (fun v => (a.app (q + 1)).app k (Quot.mk _ (some v), α))
        (Subtype.ext (funext fun i => ?_))
      simp only [Cube.snoc, Cube.init]
      split_ifs with hi
      · exact congrArg w.1 (Subtype.ext hi.symm)
      · rfl
  · obtain ⟨_ | w⟩ := z
    · exact hH.point k β e _
    · refine congrArg (fun v => H.app k (v, intervalEnd 0 k))
        (Prod.ext (Prod.ext (congrArg (fun v => Quot.mk _ (some v)) (Subtype.ext ?_)) rfl) ?_)
      · funext i
        simp only [Cube.snoc, Cube.init]
        rw [dif_neg (by have := i.2.2; omega)]
      · simp [Cube.snoc]

/-- The map of the next level and the homotopy to it, from the map of a level. -/
theorem exists_step [Mono j] (hF : ∀ m, SSet.KanComplex (F.X m))
    (hb : ∀ k (α : A.obj k),
      b.app k (j.app k α) = (a.app n).app k (FreeSpectrum.cell le_rfl (Cube.empty n k), α))
    (q : ℕ) (L : {L : level n q ⊗ B ⟶ F.X q // IsLevelMap j a b q L}) :
    ∃ p : {L' : level n (q + 1) ⊗ B ⟶ F.X (q + 1) // IsLevelMap j a b (q + 1) L'} ×
        (((level n q ⊗ B) ⊗ Δ[1]) ⊗ Δ[1] ⟶ F.X (q + 1)),
      IsHomotopy j a q L.1 p.2 ∧ ∀ k (z : (level n q).obj k) (β : B.obj k) e,
        p.2.app k (((z, β), e), intervalEnd 0 k) =
          p.1.1.app k (((FreeSpectrum.obj n).σ q).app k (z, e), β) := by
  by_cases hq : n ≤ q
  · obtain ⟨H, hH⟩ := exists_homotopy hF L.2
    obtain ⟨L', hL', h0⟩ := exists_levelMap_succ (b := b) hq hH
    exact ⟨(⟨L', hL'⟩, H), hH, h0⟩
  · obtain ⟨L', hL'⟩ : ∃ L', IsLevelMap j a b (q + 1) L' := by
      by_cases hq' : q + 1 < n
      · exact ⟨_, isLevelMap_base_of_lt j a b hq'⟩
      · obtain rfl : n = q + 1 := by omega
        exact exists_levelMap_self j a b hb
    refine ⟨(⟨L', hL'⟩, toUnit _ ≫ F.base (q + 1)),
      isHomotopy_base_of_lt j a b (by omega) L.2, fun k z β e => ?_⟩
    exact (((congrArg (fun z => L'.app k (((FreeSpectrum.obj n).σ q).app k (z, e), β))
      (eq_base_of_lt (by omega) z)).trans ((congrArg (fun z => L'.app k (z, β))
        (σ_base_apply (FreeSpectrum.obj n) q k e)).trans (hL'.base k β)))).symm

/-- The first level. -/
theorem exists_levelMap_zero
    (hb : ∀ k (α : A.obj k),
      b.app k (j.app k α) = (a.app n).app k (FreeSpectrum.cell le_rfl (Cube.empty n k), α)) :
    ∃ L, IsLevelMap j a b 0 L := by
  cases n with
  | zero => exact exists_levelMap_self j a b hb
  | succ n => exact ⟨_, isLevelMap_base_of_lt j a b n.succ_pos⟩

/-- A family on the free spectrum extends with a prescribed value at the cell without
coordinates. -/
theorem exists_family [Mono j] (hF : ∀ m, SSet.KanComplex (F.X m))
    (hb : ∀ k (α : A.obj k),
      b.app k (j.app k α) = (a.app n).app k (FreeSpectrum.cell le_rfl (Cube.empty n k), α)) :
    ∃ c : CoherentSpectrumMap (FreeSpectrum.obj n) F B, c.precomp j = a ∧
      ∀ k (β : B.obj k), (c.app n).app k (FreeSpectrum.cell le_rfl (Cube.empty n k), β) =
        b.app k β := by
  choose step hstep₁ hstep₂ using exists_step (n := n) hF hb
  let L : ∀ q, {L : level n q ⊗ B ⟶ F.X q // IsLevelMap j a b q L} := fun q =>
    Nat.rec ⟨_, (exists_levelMap_zero hb).choose_spec⟩ (fun q Lq => (step q Lq).1) q
  refine ⟨ofApply (E := FreeSpectrum.obj n) (fun q => (L q).1) (fun q => (step q (L q)).2)
    (fun q k β => (L q).2.base k β) (fun q k z β e => hstep₂ q (L q) k z β e)
    (fun q k z β e => (hstep₁ q (L q)).one k z β e)
    (fun q k β e h => (hstep₁ q (L q)).point k β e h)
    (fun q k z β e h he => (hstep₁ q (L q)).boundary k z β e h he), ?_, fun k β => ?_⟩
  · exact ext_apply (fun q k z α => (L q).2.agree k z α)
      fun q k z α e h => (hstep₁ q (L q)).agree k z α e h
  · exact (L n).2.cell rfl k _ β

end Evaluation

variable {F}

/-- **Evaluation is a weak equivalence.** -/
theorem isWeakEquivalence_evalLevel (hF : ∀ m, SSet.KanComplex (F.X m)) (n : ℕ) :
    IsWeakEquivalence (evalLevel F n) := by
  refine isWeakEquivalence_of_rlp_monomorphisms fun A B j hj => ?_
  have : Mono j := hj
  refine ⟨fun {top bottom} sq => ?_⟩
  have hb : ∀ k (α : A.obj k), bottom.app k (j.app k α) =
      ((homEquiv top).app n).app k (cell le_rfl (Cube.empty n k), α) := fun k α =>
    (congrArg (fun t => t.app k α) sq.w).symm
  obtain ⟨c, hc, hc'⟩ := Evaluation.exists_family (a := homEquiv top) (b := bottom) hF hb
  refine CommSq.HasLift.mk' ⟨homEquiv.symm c, homEquiv.injective ?_, ?_⟩
  · rw [homEquiv_comp, Equiv.apply_symm_apply, hc]
  · ext k β
    exact (congrArg (fun d => (CoherentSpectrumMap.app d n).app k (cell le_rfl (Cube.empty n k), β))
      (Equiv.apply_symm_apply homEquiv c)).trans (hc' k β)

/-- **The strict map from a spectrum with Kan levels is a weak equivalence at every level.** -/
theorem isWeakEquivalence_strictUnit (hF : ∀ m, SSet.KanComplex (F.X m)) (n : ℕ) :
    IsWeakEquivalence ((strictUnit F).app n) := by
  refine IsWeakEquivalence.of_comp_right (isWeakEquivalence_evalLevel hF n) ?_
  rw [strictUnit_evalLevel]
  exact isWeakEquivalence_id _

end CobordismProgram
