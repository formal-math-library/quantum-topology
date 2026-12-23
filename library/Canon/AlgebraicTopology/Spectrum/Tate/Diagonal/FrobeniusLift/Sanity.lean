import Canon.AlgebraicTopology.Spectrum.Tate.Diagonal.FrobeniusLift
import Canon.Lemmas.InfinityCat.TwoCells
import Canon.Lemmas.Quasicategory.CurryEvaluation
import Canon.Lemmas.SSet.HomSpaceNerve

/-!
# Tests for Frobenius lifts

A Frobenius lift exists exactly when the Frobenius map factors through the canonical map in the
homotopy category. Trivial cyclotomic spectra have one, and a lift for the circle restricts to one
for `C_{p^∞}`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
open SSet.Truncated (HomotopyCategory)

namespace SSet.FrobeniusLiftSanity

variable {C : QCat.{u}} {B : SSet.{u}}

/-- The canonical map at `X` starts at the homotopy fixed points `f_* X`. -/
theorem faceOf_one_can {f : B ⟶ B} (τ : ResidualTate C f) (X : (localSystems B C).obj _⦋0⦌) :
    faceOf 1 ((evalAt _ X).app _ τ.can) = τ.push.pushRight.hom.app _ X := by
  have h : faceOf 1 ((evalAt _ X).app _ τ.can) = (evalAt _ X).app _ (faceOf 1 τ.can) :=
    (NatTrans.naturality_apply (evalAt _ X) (SimplexCategory.δ 1).op τ.can).symm
  rw [h, τ.can_src, ← yonedaEquiv_comp, curry_comp_evalAt, lift_fst_assoc, const_comp]
  exact yonedaEquiv_const _

/-- The canonical map at `X` ends at the Tate construction. -/
theorem faceOf_zero_can {f : B ⟶ B} (τ : ResidualTate C f) (X : (localSystems B C).obj _⦋0⦌) :
    faceOf 0 ((evalAt _ X).app _ τ.can) = τ.functor.app _ X := by
  have h : faceOf 0 ((evalAt _ X).app _ τ.can) = (evalAt _ X).app _ (faceOf 0 τ.can) :=
    (NatTrans.naturality_apply (evalAt _ X) (SimplexCategory.δ 0).op τ.can).symm
  rw [h, ResidualTate.functor, homOfVertex, SSet.yonedaEquiv_symm_zero, uncurry_eq,
    lift_whiskerLeft_assoc, comp_const]
  let L := (localSystems B C).obj
  let t : ((ihom L).obj L) _⦋0⦌ := faceOf 0 τ.can
  change ((ihom.ev L).app L).app (Opposite.op ⦋0⦌) ((SSet.const X).app _ t, t) =
    ((ihom.ev L).app L).app (Opposite.op ⦋0⦌) (X, (SSet.const t).app _ X)
  rw [SSet.const_app_vertex, SSet.const_app_vertex]

/-- The canonical map `can : X^{hC_p} ⟶ X^{tC_p}`. -/
def canEdge {f : B ⟶ B} (τ : ResidualTate C f) (X : (localSystems B C).obj _⦋0⦌) :
    Edge (τ.push.pushRight.hom.app _ X) (τ.functor.app _ X) :=
  Edge.mk ((evalAt _ X).app _ τ.can) (faceOf_one_can τ X) (faceOf_zero_can τ X)

variable {ι : Type} {f : ι → (B ⟶ B)} {τ : ∀ i, ResidualTate C (f i)} {X : FrobeniusSpectrum τ}
  {i : ι}

/-- **There is a Frobenius lift exactly when the Frobenius map factors through `can`** in the
homotopy category of `Fun(B, C)`. -/
theorem nonempty_iff : Nonempty (FrobeniusLift X i) ↔
    ∃ l : hoObj X.obj ⟶ hoObj ((τ i).push.pushRight.hom.app _ X.obj),
      l ≫ HomotopyCategory.homMk (canEdge (τ i) X.obj).toTruncated =
        HomotopyCategory.homMk (X.frob i).toTruncated := by
  have : (localSystems B C).obj.Quasicategory := (localSystems B C).property
  constructor
  · rintro ⟨L⟩
    exact ⟨_, (InfinityCat.TwoCells.nonempty_compStruct_iff L.lift (canEdge (τ i) X.obj)
      (X.frob i)).1 ⟨.mk L.homotopy L.homotopy_lift L.homotopy_can L.homotopy_frob⟩⟩
  · rintro ⟨l, hl⟩
    obtain ⟨e, rfl⟩ := InfinityCat.TwoCells.exists_homMk_eq l
    obtain ⟨s⟩ := (InfinityCat.TwoCells.nonempty_compStruct_iff _ _ _).2 hl
    exact ⟨⟨e, s.simplex, s.d₂, s.d₀, s.d₁⟩⟩

/-- A constant family is its own restriction along any map. -/
theorem localSystemPullback_const (f : B ⟶ B) (x : C.obj _⦋0⦌) :
    (localSystemPullback f C).hom.app _ ((constLocalSystem B C).hom.app _ x) =
      (constLocalSystem B C).hom.app _ x := by
  have h : constLocalSystem B C ≫ localSystemPullback f C = constLocalSystem B C :=
    ObjectProperty.hom_ext _ (by
      change curry (snd _ _) ≫ (pre f).app _ = curry (snd _ _)
      rw [curry_pre_app, whiskerRight_snd])
  exact congrArg (fun g => g.hom.app _ x) h

/-- A trivial Frobenius spectrum, such as the cyclotomic sphere, has a Frobenius lift: the unit
`x ⟶ x^{hC_p}`. -/
theorem nonempty_of_isTrivialFrobenius {x : C.obj _⦋0⦌} (h : IsTrivialFrobenius X x) :
    Nonempty (FrobeniusLift X i) := by
  obtain ⟨hX, h⟩ := h
  obtain ⟨-, σ, -, -, -, -, h₀, h₁⟩ := h i
  have hp : (localSystemPullback (f i) C).hom.app _ X.obj = X.obj := by
    rw [hX, localSystemPullback_const]
  rw [hp] at h₀
  refine ⟨⟨Edge.mk (faceOf 2 σ) ?_ ?_, σ, rfl, h₀, h₁⟩⟩
  · exact (δ_comp_δ_self_apply (i := (1 : Fin 2)) σ).symm.trans
      ((congrArg (faceOf 1) h₁).trans (X.frob i).src_eq)
  · exact (δ_comp_δ_apply (i := 0) (j := 1) (by decide) σ).trans
      ((congrArg (faceOf 1) h₀).trans (faceOf_one_can _ _))

/-- Four triangles of a quasicategory: if `φ = c ∘ a`, `ψ = β ∘ φ` and `β ∘ c = k ∘ b`, then
`ψ = k ∘ (b ∘ a)`. -/
theorem exists_triangle {E : SSet.{u}} [Quasicategory E] {x₀ x₁ x₂ x₃ y : E _⦋0⦌} {a : Edge x₀ x₁}
    {c : Edge x₁ x₂} {φ : Edge x₀ x₂} {β : Edge x₂ x₃} {ψ : Edge x₀ x₃} {d : Edge x₁ x₃}
    {b : Edge x₁ y} {k : Edge y x₃} (ρ : Edge.CompStruct a c φ) (σ : Edge.CompStruct φ β ψ)
    (σ₁ : Edge.CompStruct c β d) (σ₂ : Edge.CompStruct b k d) :
    ∃ m : Edge x₀ y, Nonempty (Edge.CompStruct m k ψ) := by
  obtain ⟨m, hm⟩ := InfinityCat.TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk a.toTruncated ≫ HomotopyCategory.homMk b.toTruncated)
  refine ⟨m, (InfinityCat.TwoCells.nonempty_compStruct_iff _ _ _).2 ?_⟩
  rw [hm, Category.assoc, (InfinityCat.TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨σ₂⟩,
    ← (InfinityCat.TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨σ₁⟩, ← Category.assoc,
    (InfinityCat.TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨ρ⟩,
    (InfinityCat.TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨σ⟩]

/-- **A Frobenius lift for the circle restricts to one for `C_{p^∞}`**, the book's notion. -/
theorem nonempty_of_isPrimeTorsionRestriction {T : CircleDatum.{u}} {ι : Type}
    {P : ι → Nat.Primes} {τ : ∀ i, ResidualTate C (T.frob (P i))} {X : FrobeniusSpectrum τ} {i : ι}
    {τ' : ResidualTate C (primeTorsionCircle.frobMap (P i))} {Y : PCyclotomicSpectrum (P i) τ'}
    (h : IsPrimeTorsionRestriction X i Y) (L : FrobeniusLift X i) :
    Nonempty (FrobeniusLift Y ()) := by
  let E := (localSystems (nerve (SingleObj (primeTorsionCircle.{u} (P i)))) C).obj
  have : E.Quasicategory := (localSystems _ C).property
  obtain ⟨y, φ'⟩ := Y
  obtain ⟨hy, β, bc, d, σ, σ₁, σ₂, -, -, -, -, -, -, -, -, s₂, s₀, s₁, t₂, t₀, t₁, u₂, u₀, u₁, -⟩ := h
  subst hy
  let r := (localSystemPullback (T.incl (P i)) C).hom
  have e₁ (s : E _⦋2⦌) : faceOf 1 (faceOf 1 s) = faceOf 1 (faceOf 2 s) :=
    δ_comp_δ_self_apply (i := (1 : Fin 2)) s
  have e₂ (s : E _⦋2⦌) : faceOf 0 (faceOf 2 s) = faceOf 1 (faceOf 0 s) :=
    δ_comp_δ_apply (i := 0) (j := 1) (by decide) s
  have e₀ (s : E _⦋2⦌) : faceOf 0 (faceOf 0 s) = faceOf 0 (faceOf 1 s) :=
    δ_comp_δ_self_apply (i := (0 : Fin 2)) s
  have hβ₁ : faceOf 1 β = r.app _ ((τ i).functor.app _ X.obj) := by
    rw [← s₀, ← e₂, s₂]
    exact ((X.frob i).map r).tgt_eq
  have hβ₀ : faceOf 0 β = τ'.functor.app _ (r.app _ X.obj) := by
    rw [← s₀, e₀, s₁]
    exact (φ' ()).tgt_eq
  have hd₁ : faceOf 1 d = r.app _ ((τ i).push.pushRight.hom.app _ X.obj) := by
    rw [← t₁, e₁, t₂]
    exact ((canEdge (τ i) X.obj).map r).src_eq
  have hd₀ : faceOf 0 d = τ'.functor.app _ (r.app _ X.obj) := by rw [← t₁, ← e₀, t₀, hβ₀]
  have hb₁ : faceOf 1 bc = r.app _ ((τ i).push.pushRight.hom.app _ X.obj) := by
    rw [← u₂, ← e₁, u₁, hd₁]
  have hb₀ : faceOf 0 bc = τ'.push.pushRight.hom.app _ (r.app _ X.obj) := by
    rw [← u₂, e₂, u₀]
    exact faceOf_one_can _ _
  let ρ : Edge.CompStruct L.lift (canEdge (τ i) X.obj) (X.frob i) :=
    .mk L.homotopy L.homotopy_lift L.homotopy_can L.homotopy_frob
  obtain ⟨m, ⟨s⟩⟩ := exists_triangle (β := Edge.mk β hβ₁ hβ₀) (ψ := φ' ()) (d := Edge.mk d hd₁ hd₀)
    (b := Edge.mk bc hb₁ hb₀) (k := canEdge τ' _) (ρ.map r) (.mk σ s₂ s₀ s₁) (.mk σ₁ t₂ t₀ t₁)
    (.mk σ₂ u₂ u₀ u₁)
  exact ⟨⟨m, s.simplex, s.d₂, s.d₀, s.d₁⟩⟩

end SSet.FrobeniusLiftSanity

end
