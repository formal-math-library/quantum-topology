import Canon.Lemmas.CobordismProgram.LoopLevelEquivalence
import Canon.Lemmas.CobordismProgram.SpectrumMaps.Restriction
import Canon.CobordismProgram.InvertibleTheories.Proofs.Spectra.WedgeProduct.CylinderExtension
import Canon.Lemmas.HigherCat.IntervalVertices

/-!
# Restriction along a subspectrum that one suspension reaches

Let `i : E ⟶ P` be a monomorphism of spectra with squares `P_n × Δ[1] × Δ[1] → P_(n+1)` that are
the structure map on one side and lie in `E` on the other three sides and over `E`.  Into an
Ω-spectrum of Kan complexes every family of coherent maps on `E` then extends to `P`, relative to
every family with smaller parameters: a value on `P_n` is the loop that fills the three sides, and
two such fillings are homotopic.  So restriction along `i` is a weak equivalence of the spaces of
maps.

## Main definitions

* `CobordismProgram.CoherentSpectrumMap.SquaresInto`: the conditions on the squares.

## Main statements

* `CobordismProgram.CoherentSpectrumMap.exists_extension_of_squares`
* `CobordismProgram.coherentMapsSpace.isWeakEquivalence_restriction_of_squares`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat

open scoped SSet.modelCategoryQuillen

noncomputable section

namespace CobordismProgram

namespace CoherentSpectrumMap

open SSet (loopLift loopEval loopLevel_hom_ext whiskerRight_loopLift_loopEval
  whiskerLeft_boundary_loopEval)

variable {E P F : SSet.Spectrum.{u}}

/-- Squares `((x, t), e)` in the levels above that are the structure map at `t = 1` and lie in
the image of `i` at `t = 0`, at the ends of `e`, and over the image of `i`. -/
structure SquaresInto (i : E ⟶ P) (Θ : ∀ n, (P.X n ⊗ Δ[1]) ⊗ Δ[1] ⟶ P.X (n + 1)) : Prop where
  /-- The side `t = 1` is the structure map. -/
  top : ∀ n k x e, (Θ n).app k ((x, intervalEnd 1 k), e) = (P.σ n).app k (x, e)
  /-- The side `t = 0` lies in the image. -/
  bottom : ∀ n k x e, (Θ n).app k ((x, intervalEnd 0 k), e) ∈
    (SSet.Subcomplex.range (i.app (n + 1))).obj k
  /-- The sides at the ends of `e` lie in the image. -/
  side : ∀ n k x t (e : (Δ[1] : SSet.{u}).obj k),
    e ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj k →
      (Θ n).app k ((x, t), e) ∈ (SSet.Subcomplex.range (i.app (n + 1))).obj k
  /-- The squares over the image lie in the image. -/
  image : ∀ n k x t e, x ∈ (SSet.Subcomplex.range (i.app n)).obj k →
    (Θ n).app k ((x, t), e) ∈ (SSet.Subcomplex.range (i.app (n + 1))).obj k

/-- The vertex `0` of the interval, as a subcomplex. -/
abbrev vertexZero : (Δ[1] : SSet.{u}).Subcomplex :=
  SSet.Subcomplex.range (SSet.const (X := (Δ[0] : SSet.{u}))
    (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)))

/-- The vertex includes by a weak equivalence. -/
theorem isWeakEquivalence_vertexZero_ι : IsWeakEquivalence (vertexZero.{u}).ι := by
  have : Mono (SSet.const (X := (Δ[0] : SSet.{u}))
      (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : _ ⟶ (Δ[1] : SSet.{u})) :=
    SSet.stdSimplex.isTerminalObj₀.mono_from _
  exact isWeakEquivalence_range_ι _ (isWeakEquivalence_stdSimplex_one_vertex _)

/-- Maps into loops with equal evaluations have equal values. -/
theorem loop_app_eq {Z Z' L : SSet.{u}} {ℓ : 𝟙_ SSet.{u} ⟶ L}
    (p : Z ⟶ SSet.SymmetricSpectrum.loopLevel L ℓ) (q : Z' ⟶ SSet.SymmetricSpectrum.loopLevel L ℓ)
    {k : SimplexCategoryᵒᵖ} {z : Z.obj k} {z' : Z'.obj k}
    (h : ∀ {m} (θ : k ⟶ m) e, loopEval.app m (p.app m (Z.map θ z), e) =
      loopEval.app m (q.app m (Z'.map θ z'), e)) :
    p.app k z = q.app k z' := by
  apply Subtype.ext
  ext m w
  induction m using Opposite.rec with | _ m => ?_
  obtain ⟨s, t⟩ := w
  obtain ⟨φ, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective s
  have hp := SSet.loopEval_app_map (p.app k z) φ t
  have hq := SSet.loopEval_app_map (q.app k z') φ t
  rw [← NatTrans.naturality_apply p φ.op z] at hp
  rw [← NatTrans.naturality_apply q φ.op z'] at hq
  exact hp.symm.trans ((h φ.op t).trans hq)

/-- The value of a lift into loops. -/
theorem loopEval_loopLift {Z L : SSet.{u}} {ℓ : 𝟙_ SSet.{u} ⟶ L} (G : Z ⊗ Δ[1] ⟶ L)
    (hG : Z ◁ (∂Δ[1]).ι ≫ G = toUnit _ ≫ ℓ) (k : SimplexCategoryᵒᵖ) (z : Z.obj k)
    (e : (Δ[1] : SSet.{u}).obj k) :
    loopEval.app k ((loopLift G hG).app k z, e) = G.app k (z, e) :=
  congrArg (fun t => t.app k (z, e)) (whiskerRight_loopLift_loopEval G hG)

/-- A loop is at the base point at the ends. -/
theorem loopEval_boundary {L : SSet.{u}} (ℓ : 𝟙_ SSet.{u} ⟶ L) (k : SimplexCategoryᵒᵖ)
    (y : (SSet.SymmetricSpectrum.loopLevel L ℓ).obj k) {e : (Δ[1] : SSet.{u}).obj k}
    (he : e ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj k) :
    loopEval.app k (y, e) = ℓ.app k PUnit.unit :=
  congrArg (fun t => t.app k (y, ⟨e, he⟩)) whiskerLeft_boundary_loopEval

variable {K L : SSet.{u}} (i : E ⟶ P) (j : L ⟶ K) (a : CoherentSpectrumMap E F K)
  (b : CoherentSpectrumMap P F L)

/-- The pairs on which the values are prescribed. -/
abbrev prescribed (n : ℕ) : (P.X n ⊗ K).Subcomplex :=
  (SSet.Subcomplex.range (i.app n)).unionProd (SSet.Subcomplex.range j)

/-- A pair has a prescribed value when it lies among the prescribed ones. -/
theorem exists_levelRel (n : ℕ) (k : SimplexCategoryᵒᵖ) (w : (P.X n ⊗ K).obj k)
    (hw : w ∈ (prescribed i j n).obj k) : ∃ y, LevelRel i j a b n k w y := by
  obtain ⟨x, κ⟩ := w
  rcases (SSet.Subcomplex.mem_unionProd_iff _ _ _).1 hw with ⟨κ', hκ⟩ | ⟨y, hy⟩
  · exact ⟨_, hκ ▸ LevelRel.right x κ'⟩
  · exact ⟨_, hy ▸ LevelRel.left y κ⟩

open Classical in
/-- The prescribed values of the homotopies, before the levels are chosen. -/
def stepValue (n : ℕ) (k : SimplexCategoryᵒᵖ) (x : (P.X n).obj k) (κ : K.obj k)
    (e h : (Δ[1] : SSet.{u}).obj k) : (F.X (n + 1)).obj k :=
  if hx : ∃ y, (i.app n).app k y = x then (a.homotopy n).app k (((hx.choose, κ), e), h)
  else if hκ : ∃ κ', j.app k κ' = κ then (b.homotopy n).app k (((x, hκ.choose), e), h)
  else baseAt F (n + 1) k

section

variable [Mono j] (hi : ∀ m, Mono (i.app m)) (hab : source i b = a.precomp j)

omit [Mono j] in
include hi in
/-- The prescribed value over the subspectrum. -/
theorem stepValue_left (n : ℕ) (k : SimplexCategoryᵒᵖ) (y : (E.X n).obj k) (κ : K.obj k)
    (e h : (Δ[1] : SSet.{u}).obj k) :
    stepValue i j a b n k ((i.app n).app k y) κ e h = (a.homotopy n).app k (((y, κ), e), h) := by
  have hy : ∃ y', (i.app n).app k y' = (i.app n).app k y := ⟨y, rfl⟩
  unfold stepValue
  rw [dif_pos hy, (mono_iff_injective ((i.app n).app k)).1 inferInstance hy.choose_spec]

include hi hab in
/-- The prescribed value over the smaller parameters. -/
theorem stepValue_right (n : ℕ) (k : SimplexCategoryᵒᵖ) (x : (P.X n).obj k) (κ : L.obj k)
    (e h : (Δ[1] : SSet.{u}).obj k) :
    stepValue i j a b n k x (j.app k κ) e h = (b.homotopy n).app k (((x, κ), e), h) := by
  by_cases hx : ∃ y, (i.app n).app k y = x
  · obtain ⟨y, rfl⟩ := hx
    rw [stepValue_left i j a b hi, compatible_homotopy i j a b hab]
  · have hκ : ∃ κ', j.app k κ' = j.app k κ := ⟨κ, rfl⟩
    unfold stepValue
    rw [dif_neg hx, dif_pos hκ, (mono_iff_injective (j.app k)).1 inferInstance hκ.choose_spec]

/-- The prescribed homotopies, as a map. -/
def stepMap (n : ℕ) : ((prescribed i j n : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ F.X (n + 1) where
  app k := ↾fun p => stepValue i j a b n k p.1.1.1.1 p.1.1.1.2 p.2 p.1.2
  naturality k l θ := by
    ext ⟨⟨⟨⟨x, κ⟩, hw⟩, h⟩, e⟩
    change stepValue i j a b n l ((P.X n).map θ x) (K.map θ κ) ((Δ[1] : SSet.{u}).map θ e)
      ((Δ[1] : SSet.{u}).map θ h) = (F.X (n + 1)).map θ (stepValue i j a b n k x κ e h)
    rcases (SSet.Subcomplex.mem_unionProd_iff _ _ _).1 hw with ⟨κ', hκ⟩ | ⟨y, hy⟩
    · obtain rfl : j.app k κ' = κ := hκ
      rw [← NatTrans.naturality_apply j θ κ', stepValue_right i j a b hi hab,
        stepValue_right i j a b hi hab]
      exact NatTrans.naturality_apply (b.homotopy n) θ
        ((((x, κ'), e), h) : (((P.X n ⊗ L) ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u}).obj k)
    · obtain rfl : (i.app n).app k y = x := hy
      rw [← NatTrans.naturality_apply (i.app n) θ y, stepValue_left i j a b hi,
        stepValue_left i j a b hi]
      exact NatTrans.naturality_apply (a.homotopy n) θ
        ((((y, κ), e), h) : (((E.X n ⊗ K) ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u}).obj k)

include hi hab in
/-- The prescribed homotopies are at the base point at the ends of the circle. -/
theorem stepValue_boundary (n : ℕ) (k : SimplexCategoryᵒᵖ) (x : (P.X n).obj k) (κ : K.obj k)
    (hw : (x, κ) ∈ (prescribed i j n).obj k) {e : (Δ[1] : SSet.{u}).obj k}
    (he : e ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj k) (h : (Δ[1] : SSet.{u}).obj k) :
    stepValue i j a b n k x κ e h = baseAt F (n + 1) k := by
  rcases (SSet.Subcomplex.mem_unionProd_iff _ _ _).1 hw with ⟨κ', hκ⟩ | ⟨y, hy⟩
  · obtain rfl : j.app k κ' = κ := hκ
    rw [stepValue_right i j a b hi hab]
    exact homotopy_boundary_apply b n k x κ' he h
  · obtain rfl : (i.app n).app k y = x := hy
    rw [stepValue_left i j a b hi]
    exact homotopy_boundary_apply a n k y κ he h

include hi hab in
/-- The prescribed homotopy ends at the prescribed value followed by the suspension. -/
theorem stepValue_one (n : ℕ) (k : SimplexCategoryᵒᵖ) (x : (P.X n).obj k) (κ : K.obj k)
    (e : (Δ[1] : SSet.{u}).obj k) {y : (F.X n).obj k} (hy : LevelRel i j a b n k (x, κ) y) :
    stepValue i j a b n k x κ e (intervalEnd 1 k) = (F.σ n).app k (y, e) := by
  cases hy with
  | left x' =>
    rw [stepValue_left i j a b hi]
    exact homotopy_one_apply a n k x' κ e
  | right _ κ' =>
    rw [stepValue_right i j a b hi hab]
    exact homotopy_one_apply b n k x κ' e

include hi hab in
/-- The prescribed homotopy starts at the suspension followed by a prescribed value. -/
theorem stepValue_zero (n : ℕ) (k : SimplexCategoryᵒᵖ) (x : (P.X n).obj k) (κ : K.obj k)
    (hw : (x, κ) ∈ (prescribed i j n).obj k) (e : (Δ[1] : SSet.{u}).obj k) :
    LevelRel i j a b (n + 1) k ((P.σ n).app k (x, e), κ)
      (stepValue i j a b n k x κ e (intervalEnd 0 k)) := by
  rcases (SSet.Subcomplex.mem_unionProd_iff _ _ _).1 hw with ⟨κ', hκ⟩ | ⟨y, hy⟩
  · obtain rfl : j.app k κ' = κ := hκ
    rw [stepValue_right i j a b hi hab, homotopy_zero_apply]
    exact .right _ _
  · obtain rfl : (i.app n).app k y = x := hy
    rw [stepValue_left i j a b hi, homotopy_zero_apply, ← hom_σ_apply]
    exact .left _ _

variable (Θ : ∀ n, (P.X n ⊗ Δ[1]) ⊗ Δ[1] ⟶ P.X (n + 1)) (hΘ : SquaresInto i Θ)
  (hF : ∀ m, SSet.KanComplex (F.X m))

/-- The squares with parameters. -/
def squareMap (n : ℕ) : ((P.X n ⊗ K) ⊗ Δ[1]) ⊗ Δ[1] ⟶ P.X (n + 1) ⊗ K where
  app k := ↾fun p => ((Θ n).app k ((p.1.1.1, p.1.2), p.2), p.1.1.2)
  naturality k l θ := by
    ext ⟨⟨⟨x, κ⟩, t⟩, e⟩
    exact congrArg (fun y => (y, K.map θ κ))
      (NatTrans.naturality_apply (Θ n) θ
        (((x, t), e) : ((P.X n ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u}).obj k))

/-- The three sides and the prescribed pairs. -/
abbrev openBox (n : ℕ) : (((P.X n ⊗ K) ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u}).Subcomplex :=
  ((prescribed i j n).unionProd vertexZero).unionProd
    (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)

omit [Mono j] in
/-- The open box includes by a weak equivalence. -/
theorem isWeakEquivalence_openBox_ι (n : ℕ) : IsWeakEquivalence (openBox i j n).ι :=
  (Extension.isWeakEquivalence_unionProd_right _ isWeakEquivalence_vertexZero_ι).unionProd_ι _

omit [Mono j] in
include hΘ in
/-- The squares carry the open box to prescribed pairs. -/
theorem squareMap_mem (n : ℕ) (k : SimplexCategoryᵒᵖ)
    (z : (((P.X n ⊗ K) ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u}).obj k) (hz : z ∈ (openBox i j n).obj k) :
    (squareMap Θ n).app k z ∈ (prescribed i j (n + 1)).obj k := by
  obtain ⟨⟨⟨x, κ⟩, t⟩, e⟩ := z
  refine (SSet.Subcomplex.mem_unionProd_iff _ _ _).2 ?_
  rcases (SSet.Subcomplex.mem_unionProd_iff _ _ _).1 hz with he | h
  · exact Or.inr (hΘ.side n k x t e he)
  rcases (SSet.Subcomplex.mem_unionProd_iff _ _ _).1 h with ht | h
  · obtain ⟨_, rfl⟩ := ht
    exact Or.inr (hΘ.bottom n k x e)
  rcases (SSet.Subcomplex.mem_unionProd_iff _ _ _).1 h with hκ | hx
  · exact Or.inl hκ
  · exact Or.inr (hΘ.image n k x t e hx)

include hi hab hΘ hF in
/-- The three sides extend over the square. -/
theorem exists_filling (n : ℕ) :
    ∃ G : ((P.X n ⊗ K) ⊗ Δ[1]) ⊗ Δ[1] ⟶ F.X (n + 1), ∀ k z y, z ∈ (openBox i j n).obj k →
      LevelRel i j a b (n + 1) k ((squareMap Θ n).app k z) y → G.app k z = y := by
  have := hF (n + 1)
  refine exists_extension_rel (isWeakEquivalence_openBox_ι i j n)
    (fun k z y => LevelRel i j a b (n + 1) k ((squareMap Θ n).app k z) y)
    (fun k z y y' h h' => levelRel_unique i j a b hi hab (n + 1) k _ y y' h h')
    (fun {k l} θ z y h => ?_) fun k z hz =>
      exists_levelRel i j a b (n + 1) k _ (squareMap_mem i j Θ hΘ n k z hz)
  rw [NatTrans.naturality_apply (squareMap Θ n) θ z]
  exact levelRel_map i j a b θ _ y h

omit [Mono j] in
include hΘ in
/-- At the ends of the top side the prescribed value is the base point. -/
theorem levelRel_top_boundary (n : ℕ) (k : SimplexCategoryᵒᵖ) (x : (P.X n).obj k) (κ : K.obj k)
    {e : (Δ[1] : SSet.{u}).obj k} (he : e ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj k) :
    LevelRel i j a b (n + 1) k ((squareMap Θ n).app k (((x, κ), intervalEnd 1 k), e))
      (baseAt F (n + 1) k) := by
  change LevelRel i j a b (n + 1) k ((Θ n).app k ((x, intervalEnd 1 k), e), κ) _
  rw [hΘ.top, σ_boundary_apply P n k x he, ← hom_base_apply i, ← app_base_apply a (n + 1) k κ]
  exact .left _ _

include hi hab hΘ hF in
/-- The loop that fills the sides, deformed so that it ends at the prescribed values on the
prescribed pairs. -/
theorem exists_loop (n : ℕ) :
    ∃ (G : ((P.X n ⊗ K) ⊗ Δ[1]) ⊗ Δ[1] ⟶ F.X (n + 1))
      (S : (P.X n ⊗ K) ⊗ Δ[1] ⟶
        SSet.SymmetricSpectrum.loopLevel (F.X (n + 1)) (F.base (n + 1))),
      (∀ k z y, z ∈ (openBox i j n).obj k →
        LevelRel i j a b (n + 1) k ((squareMap Θ n).app k z) y → G.app k z = y) ∧
      (∀ k w e, loopEval.app k (S.app k (w, intervalEnd 0 k), e) =
        G.app k ((w, intervalEnd 1 k), e)) ∧
      ∀ k w h e, w ∈ (prescribed i j n).obj k →
        loopEval.app k (S.app k (w, h), e) = stepValue i j a b n k w.1 w.2 e h := by
  have := hF (n + 1)
  have := LoopLevel.kanComplex (F.base (n + 1))
  obtain ⟨G, hG⟩ := exists_filling i j a b hi hab Θ hΘ hF n
  let A := prescribed i j n
  let M := SSet.SymmetricSpectrum.loopLevel (F.X (n + 1)) (F.base (n + 1))
  let ψ : P.X n ⊗ K ⟶ M := loopLift (SSet.ι₁ ▷ Δ[1] ≫ G) (by
    ext k ⟨⟨x, κ⟩, e, he⟩
    exact hG k (((x, κ), intervalEnd 1 k), e) (baseAt F (n + 1) k)
      ((SSet.Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl he))
      (levelRel_top_boundary i j a b Θ hΘ n k x κ he))
  let hA : (A : SSet.{u}) ⊗ Δ[1] ⟶ M := loopLift (stepMap i j a b hi hab n) (by
    ext k ⟨⟨⟨⟨x, κ⟩, hw⟩, h⟩, e, he⟩
    exact stepValue_boundary i j a b hi hab n k x κ hw he h)
  have eψ : ∀ k w e, loopEval.app k (ψ.app k w, e) = G.app k ((w, intervalEnd 1 k), e) :=
    fun k w e => (loopEval_loopLift (SSet.ι₁ ▷ Δ[1] ≫ G) _ k w e).trans rfl
  have eA : ∀ k (w : (A : SSet.{u}).obj k) h e, loopEval.app k (hA.app k (w, h), e) =
      stepValue i j a b n k w.1.1 w.1.2 e h :=
    fun k w h e => (loopEval_loopLift (stepMap i j a b hi hab n) _ k (w, h) e).trans rfl
  have : HomotopicalAlgebra.Fibration (Limits.terminal.from M) :=
    (HomotopicalAlgebra.isFibrant_iff _).1 inferInstance
  obtain ⟨S, -, hS, hS₀⟩ := exists_lift_cylinder_of_mono A.ι (p := Limits.terminal.from M)
    (Limits.terminal.from _) hA 0 ψ (Limits.terminal.hom_ext _ _) (Limits.terminal.hom_ext _ _) (by
      ext k w
      refine loop_app_eq (A.ι ≫ ψ) (SSet.ι₀ ≫ hA) fun {m} θ e => ?_
      change loopEval.app m (ψ.app m ((P.X n ⊗ K).map θ w.1), e) =
        loopEval.app m (hA.app m ((A : SSet.{u}).map θ w, intervalEnd 0 m), e)
      rw [eψ, eA]
      generalize hv : (A : SSet.{u}).map θ w = v
      rw [show (P.X n ⊗ K).map θ w.1 = v.1 from congrArg Subtype.val hv]
      obtain ⟨⟨x, κ⟩, hw⟩ := v
      change G.app m (((x, κ), intervalEnd 1 m), e) = stepValue i j a b n m x κ e (intervalEnd 0 m)
      refine hG m (((x, κ), intervalEnd 1 m), e) _
        ((SSet.Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr
          ((SSet.Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hw)))) ?_
      change LevelRel i j a b (n + 1) m ((Θ n).app m ((x, intervalEnd 1 m), e), κ) _
      rw [hΘ.top]
      exact stepValue_zero i j a b hi hab n m _ _ hw e)
  have eS : ∀ k w, S.app k (w, intervalEnd 0 k) = ψ.app k w :=
    fun k w => congrArg (fun t => t.app k w) hS₀
  have eSA : ∀ k (w : (A : SSet.{u}).obj k) h, S.app k (w.1, h) = hA.app k (w, h) :=
    fun k w h => congrArg (fun t => t.app k (w, h)) hS
  refine ⟨G, S, hG, fun k w e => ?_, fun k w h e hw => ?_⟩
  · exact (congrArg (fun y => loopEval.app k (y, e)) (eS k w)).trans (eψ k w e)
  · exact (congrArg (fun y => loopEval.app k (y, e)) (eSA k ⟨w, hw⟩ h)).trans (eA k ⟨w, hw⟩ h e)

variable (hΩ : ∀ m, IsWeakEquivalence (F.adjointStructureMap m))

include hi hab hF hΩ in
/-- The levels: extensions of the prescribed values, with a homotopy from the end of the loop,
constant on the prescribed pairs. -/
theorem exists_level (n : ℕ) (S : (P.X n ⊗ K) ⊗ Δ[1] ⟶
      SSet.SymmetricSpectrum.loopLevel (F.X (n + 1)) (F.base (n + 1)))
    (hS : ∀ k w h e, w ∈ (prescribed i j n).obj k →
      loopEval.app k (S.app k (w, h), e) = stepValue i j a b n k w.1 w.2 e h) :
    ∃ (f : P.X n ⊗ K ⟶ F.X n) (T : (P.X n ⊗ K) ⊗ Δ[1] ⟶
        SSet.SymmetricSpectrum.loopLevel (F.X (n + 1)) (F.base (n + 1))),
      (∀ k w y, LevelRel i j a b n k w y → f.app k w = y) ∧
      (∀ k w, S.app k (w, intervalEnd 1 k) = T.app k (w, intervalEnd 0 k)) ∧
      (∀ k w, T.app k (w, intervalEnd 1 k) = (F.adjointStructureMap n).app k (f.app k w)) ∧
      ∀ k w h, w ∈ (prescribed i j n).obj k → T.app k (w, h) = T.app k (w, intervalEnd 0 k) := by
  have := hF n
  have := hF (n + 1)
  have := LoopLevel.kanComplex (F.base (n + 1))
  let A := prescribed i j n
  choose val hval using fun k (w : (A : SSet.{u}).obj k) =>
    exists_levelRel i j a b n k w.1 w.2
  let fA : (A : SSet.{u}) ⟶ F.X n :=
    { app := fun k => ↾fun w => val k w
      naturality := fun k l θ => by
        ext w
        exact levelRel_unique i j a b hi hab n l _ _ _ (hval l _)
          (levelRel_map i j a b θ w.1 _ (hval k w)) }
  have hcomm : fA ≫ F.adjointStructureMap n = A.ι ≫ SSet.ι₁ ≫ S := by
    refine loopLevel_hom_ext ?_
    ext k ⟨w, e⟩
    refine (congrArg (fun t => t.app k ((fA.app k w), e))
      (whiskerRight_loopLift_loopEval (F.σ n) (F.σ_boundary n))).trans ?_
    exact ((hS k w.1 (intervalEnd 1 k) e w.2).trans
      (stepValue_one i j a b hi hab n k _ _ e (hval k w))).symm
  obtain ⟨f, T, hfA, hT₀, hT₁, hT⟩ :=
    KanLifts.exists_lift_homotopy_rel (F.adjointStructureMap n) (hΩ n) A.ι fA (SSet.ι₁ ≫ S)
      hcomm
  refine ⟨f, T, fun k w y h => ?_, fun k w => (congrArg (fun t => t.app k w) hT₀).symm,
    fun k w => congrArg (fun t => t.app k w) hT₁, fun k w h hw => ?_⟩
  · have hw : w ∈ A.obj k := (SSet.Subcomplex.mem_unionProd_iff _ _ _).2 (by
      cases h with
      | left x κ => exact Or.inr ⟨x, rfl⟩
      | right x κ => exact Or.inl ⟨κ, rfl⟩)
    exact (congrArg (fun t => t.app k ⟨w, hw⟩) hfA).trans
      (levelRel_unique i j a b hi hab n k _ _ _ (hval k ⟨w, hw⟩) h)
  · exact (congrArg (fun t => t.app k (⟨w, hw⟩, h)) hT).trans
      (congrArg (fun t => t.app k (⟨w, hw⟩, intervalEnd 0 k)) hT).symm

include hi hab hΘ hF hΩ in
/-- **Extension of coherent families along a subspectrum reached by one suspension.** -/
theorem exists_extension_of_squares :
    ∃ c : CoherentSpectrumMap P F K, source i c = a ∧ c.precomp j = b := by
  choose G S hG hS₀ hS using exists_loop i j a b hi hab Θ hΘ hF
  choose f T hf hST hT₁ hT using fun n => exists_level i j a b hi hab hF hΩ n (S n) (hS n)
  have hbase : ∀ n k (κ : K.obj k), (f n).app k (baseAt P n k, κ) = baseAt F n k :=
    fun n k κ => (congrArg (fun x => (f n).app k (x, κ)) (hom_base_apply i n k).symm).trans
      ((hf n k _ _ (.left (baseAt E n k) κ)).trans (app_base_apply a n k κ))
  have hH : ∀ n, ∃ H : (P.X n ⊗ K) ⊗ Δ[1] ⟶
      SSet.SymmetricSpectrum.loopLevel (F.X (n + 1)) (F.base (n + 1)),
      (∀ k w e, loopEval.app k (H.app k (w, intervalEnd 0 k), e) =
        (f (n + 1)).app k ((P.σ n).app k (w.1, e), w.2)) ∧
      (∀ k w e, loopEval.app k (H.app k (w, intervalEnd 1 k), e) =
        (F.σ n).app k ((f n).app k w, e)) ∧
      ∀ k w h e, w ∈ (prescribed i j n).obj k →
        loopEval.app k (H.app k (w, h), e) = stepValue i j a b n k w.1 w.2 e h := fun n => by
    have := hF (n + 1)
    have := LoopLevel.kanComplex (F.base (n + 1))
    obtain ⟨Q, hQ₀, hQ₁, hQ⟩ := Extension.exists_homotopy_rel (openBox i j n)
      (isWeakEquivalence_openBox_ι i j n) (G n) (squareMap Θ n ≫ f (n + 1)) fun k z hz => by
        obtain ⟨y, hy⟩ := exists_levelRel i j a b (n + 1) k _ (squareMap_mem i j Θ hΘ n k z hz)
        exact (hG n k z y hz hy).trans (hf (n + 1) k _ y hy).symm
    let lift' : ((P.X n ⊗ K) ⊗ Δ[1]) ⊗ Δ[1] ⟶ (((P.X n ⊗ K) ⊗ Δ[1]) ⊗ Δ[1]) ⊗ Δ[1] :=
      { app := fun k => ↾fun p => (((p.1.1, intervalEnd 1 k), p.2), p.1.2)
        naturality := fun _ _ _ => rfl }
    let P₀ : (P.X n ⊗ K) ⊗ Δ[1] ⟶
        SSet.SymmetricSpectrum.loopLevel (F.X (n + 1)) (F.base (n + 1)) :=
      loopLift (lift' ≫ Q) (by
        ext k ⟨⟨⟨x, κ⟩, s⟩, e, he⟩
        refine (hQ k (((x, κ), intervalEnd 1 k), e) s
          ((SSet.Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl he))).trans
            (hG n k (((x, κ), intervalEnd 1 k), e) (baseAt F (n + 1) k)
              ((SSet.Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl he))
              (levelRel_top_boundary i j a b Θ hΘ n k x κ he)))
    have eP : ∀ k w s e, loopEval.app k (P₀.app k (w, s), e) =
        Q.app k (((w, intervalEnd 1 k), e), s) :=
      fun k w s e => (loopEval_loopLift (lift' ≫ Q) _ k (w, s) e).trans rfl
    have hP₀ : ∀ k w s, w ∈ (prescribed i j n).obj k →
        P₀.app k (w, s) = P₀.app k (w, intervalEnd 0 k) := fun k w s hw => by
      refine loop_app_eq P₀ P₀ fun {m} θ e => ?_
      change loopEval.app m (P₀.app m ((P.X n ⊗ K).map θ w, (Δ[1] : SSet.{u}).map θ s), e) =
        loopEval.app m (P₀.app m ((P.X n ⊗ K).map θ w, intervalEnd 0 m), e)
      rw [eP, eP]
      have hz : ((((P.X n ⊗ K).map θ w), intervalEnd 1 m), e) ∈ (openBox i j n).obj m :=
        (SSet.Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr
          ((SSet.Subcomplex.mem_unionProd_iff _ _ _).2
            (Or.inr ((prescribed i j n).map θ hw))))
      exact (hQ m _ _ hz).trans (hQ₀ m _).symm
    obtain ⟨H, hH₀, hH₁, hH⟩ := Extension.exists_homotopy_moved_ends (prescribed i j n) (S n) P₀
      (T n) (fun k w => by
        refine loop_app_eq (S n) P₀ fun {m} θ e => ?_
        change loopEval.app m ((S n).app m ((P.X n ⊗ K).map θ w, intervalEnd 0 m), e) =
          loopEval.app m (P₀.app m ((P.X n ⊗ K).map θ w, intervalEnd 0 m), e)
        refine (hS₀ n m _ e).trans ?_
        exact ((eP m _ _ e).trans (hQ₀ m _)).symm) (hST n) hP₀ (hT n)
    refine ⟨H, fun k w e => ?_, fun k w e => ?_, fun k w h e hw => ?_⟩
    · refine ((congrArg (fun y => loopEval.app k (y, e)) (hH₀ k w)).trans
        (eP k w _ e)).trans ?_
      refine (hQ₁ k ((w, intervalEnd 1 k), e)).trans ?_
      exact congrArg (fun y => (f (n + 1)).app k (y, w.2)) (hΘ.top n k w.1 e)
    · rw [hH₁, hT₁]
      exact congrArg (fun t => t.app k ((f n).app k w, e))
        (whiskerRight_loopLift_loopEval (F.σ n) (F.σ_boundary n))
    · rw [hH k w h hw, hS n k w h e hw]
  choose H hH₀ hH₁ hH' using hH
  let hom : ∀ n, ((P.X n ⊗ K) ⊗ Δ[1]) ⊗ Δ[1] ⟶ F.X (n + 1) := fun n =>
    LoopLevel.swapTimes _ ≫ H n ▷ Δ[1] ≫ loopEval
  have hbase' : ∀ n k (κ : K.obj k), (baseAt P n k, κ) ∈ (prescribed i j n).obj k :=
    fun n k κ => (SSet.Subcomplex.mem_unionProd_iff _ _ _).2
      (Or.inr ⟨baseAt E n k, hom_base_apply i n k⟩)
  refine ⟨ofApply f hom hbase (fun n k x κ e => hH₀ n k (x, κ) e)
    (fun n k x κ e => hH₁ n k (x, κ) e)
    (fun n k κ e h => (hH' n k (baseAt P n k, κ) h e (hbase' n k κ)).trans ?_)
    (fun n k x κ e h he => loopEval_boundary _ k _ he), ?_, ?_⟩
  · rw [← hom_base_apply i, stepValue_left i j a b hi]
    exact homotopy_base_apply a n k κ e h
  · refine ext_apply (fun n k x κ => hf n k _ _ (.left x κ)) fun n k x κ e h => ?_
    exact (hH' n k ((i.app n).app k x, κ) h e
      ((SSet.Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr ⟨x, rfl⟩))).trans
        (stepValue_left i j a b hi n k x κ e h)
  · refine ext_apply (fun n k x κ => hf n k _ _ (.right x κ)) fun n k x κ e h => ?_
    exact (hH' n k (x, j.app k κ) h e
      ((SSet.Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl ⟨κ, rfl⟩))).trans
        (stepValue_right i j a b hi hab n k x κ e h)

end

end CoherentSpectrumMap

namespace coherentMapsSpace

open CoherentSpectrumMap

variable {E P F : SSet.Spectrum.{u}}

/-- **Restriction along a subspectrum reached by one suspension is a weak equivalence** of the
spaces of maps into an Ω-spectrum of Kan complexes. -/
theorem isWeakEquivalence_restriction_of_squares (i : E ⟶ P) (hi : ∀ m, Mono (i.app m))
    (Θ : ∀ n, (P.X n ⊗ Δ[1]) ⊗ Δ[1] ⟶ P.X (n + 1)) (hΘ : SquaresInto i Θ)
    (hF : ∀ m, SSet.KanComplex (F.X m)) (hΩ : ∀ m, IsWeakEquivalence (F.adjointStructureMap m)) :
    IsWeakEquivalence (restriction i F) :=
  isWeakEquivalence_of_rlp_monomorphisms fun _ _ j hj => by
    have : Mono j := hj
    refine ⟨fun {top bottom} sq => ?_⟩
    have hab : source i (homEquiv top) = (homEquiv bottom).precomp j := by
      rw [← homEquiv_restriction, ← homEquiv_comp, sq.w]
    obtain ⟨c, hc, hc'⟩ := exists_extension_of_squares i j (homEquiv bottom) (homEquiv top) hi hab
      Θ hΘ hF hΩ
    refine CommSq.HasLift.mk' ⟨homEquiv.symm c, homEquiv.injective ?_, homEquiv.injective ?_⟩
    · rw [homEquiv_comp, Equiv.apply_symm_apply, hc']
    · rw [homEquiv_restriction, Equiv.apply_symm_apply, hc]

end coherentMapsSpace

end CobordismProgram
