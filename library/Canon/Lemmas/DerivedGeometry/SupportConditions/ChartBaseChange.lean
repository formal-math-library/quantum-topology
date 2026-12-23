import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.KoszulFunctor
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.FunctorialKoszulBasis
import Canon.Lemmas.DerivedGeometry.SupportConditions.PushTwisted
import Canon.Lemmas.RingTheory.BaseChangeMap

/-!
# An equivariant submodule of a push-forward at another chart

For a submodule of the push-forward of a graded module `M` from a chart, the base change to
another chart embeds into the tensor product of the functions on the arrows between the two charts
with `M`, the variables acting through the change of coordinates along these arrows.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 9.

## Main results

* `DerivedGeometry.SupportConditions.exists_chartEmbedding`: the embedding.
-/

open CategoryTheory FintypeCat Opposite
open scoped TensorProduct

universe u

noncomputable section

namespace DerivedGeometry.SupportConditions

open NerveModule

variable {U : FintypeCat.{0} ⥤ CommRingCat.{u}} {E : NerveModule U} (hE : IsCartesian E)
  (hU : IsGroupoidNerve U) {n n₂ : ℕ}
  (ξ : Fin n → (eval U point).obj E →ₗ[U.obj point] U.obj point)
  {C C₂ B : Type u} [CommRing C] [CommRing C₂] [CommRing B] [Algebra (U.obj point) C]
  [Algebra (U.obj point) C₂] [Algebra C B] (σ : C₂ →+* B) (ρ : U.obj arrowSet →+* B)
  {M : Type u} [AddCommGroup M] [Module C M] [Module (U.obj point) M]
  [IsScalarTower (U.obj point) C M]
  [Module (MvPolynomial (Fin n) C) M] [IsScalarTower C (MvPolynomial (Fin n) C) M]
  (G : PolyGrading C n M)
  (hin : ∀ c, ρ (U.map (inlHom point point) c) = σ (algebraMap (U.obj point) C₂ c))
  (hout : ∀ c, ρ (U.map (inrHom point point) c) = algebraMap C B (algebraMap (U.obj point) C c))
  (ε ε₂ : U.obj point) (hε : algebraMap (U.obj point) C ε = 1)
  (hsurj : Function.Surjective (algebraMap (U.obj point) C)) (hρ : Function.Surjective ρ)
  (hker : ∀ a, ρ a = 0 ↔
    U.map (inlHom point point) ε₂ * U.map (inrHom point point) ε * a = 0)

include hε hsurj hρ hker in
omit [IsScalarTower C (MvPolynomial (Fin n) C) M] in
/-- What a piece at the point loses at the arrows between the charts is killed by the idempotent
of the second chart. -/
theorem eq_zero_of_toTwistPiece_eq_zero (m : ℤ)
    (w : Extend (inrHom point point) (pieceModule U G m))
    (hw : toTwistPiece ρ G hout m w = 0) : U.map (inlHom point point) ε₂ • w = 0 := by
  let u : U.obj arrowSet := U.map (inlHom point point) ε₂ * U.map (inrHom point point) ε
  let l : B → U.obj arrowSet := fun b => u * Function.surjInv hρ b
  have hl : ∀ a, l (ρ a) = u * a := fun a => by
    show u * _ = u * a
    rw [← sub_eq_zero, ← mul_sub, ← hker, map_sub, Function.surjInv_eq hρ, sub_self]
  let p : M → pieceModule U G m := fun v => ⟨G.component m v, G.component_mem m v⟩
  have hp : ∀ r v, p (algebraMap (U.obj point) C r • v) = r • p v := fun r v => Subtype.ext (by
    show G.component m _ = r • G.component m v
    rw [map_smul, algebraMap_smul])
  let F : B → M → Extend (inrHom point point) (pieceModule U G m) := fun b v =>
    extTmul (inrHom point point) (l b) (p v)
  let inst := Module.compHom (U.obj arrowSet) (U.map (inrHom point point)).hom
  obtain ⟨f, hf⟩ : ∃ f : B ⊗[C] M →+ Extend (inrHom point point) (pieceModule U G m),
      ∀ b v, f (b ⊗ₜ v) = F b v := by
    refine ⟨TensorProduct.liftAddHom (AddMonoidHom.mk' (fun b => AddMonoidHom.mk' (F b)
      fun v v' => ?_) fun b b' => AddMonoidHom.ext fun v => ?_) fun r b v => ?_, fun _ _ => rfl⟩
    · exact (congrArg (extTmul (inrHom point point) (l b))
        (show p (v + v') = p v + p v' from Subtype.ext (map_add _ _ _))).trans
          (extTmul_add _ _ _ _)
    · obtain ⟨a, rfl⟩ := hρ b
      obtain ⟨a', rfl⟩ := hρ b'
      show extTmul _ (l (ρ a + ρ a')) _ = extTmul _ (l (ρ a)) _ + extTmul _ (l (ρ a')) _
      rw [← map_add ρ, hl, hl, hl, mul_add]
      exact TensorProduct.add_tmul _ _ (p v)
    · obtain ⟨r, rfl⟩ := hsurj r
      obtain ⟨a, rfl⟩ := hρ b
      show F (algebraMap _ C r • ρ a) v = F (ρ a) (algebraMap _ C r • v)
      rw [Algebra.smul_def, ← hout, ← map_mul]
      show extTmul _ (l _) _ = extTmul _ (l _) _
      rw [hl, hl, hp, extTmul_smul, smul_extTmul, mul_left_comm]
  have key : ∀ w, f (toTwistPiece ρ G hout m w) = U.map (inlHom point point) ε₂ • w := fun w => by
    induction w using extend_induction _ with
    | zero => rw [map_zero, map_zero, smul_zero]
    | tmul a v =>
      rw [toTwistPiece_tmul, hf]
      show extTmul _ (l (ρ a)) (p v.1) = _
      have hv : p v.1 = v := Subtype.ext ((G.component_of_mem v.2).trans (if_pos rfl))
      have hεv : ε • v = v := Subtype.ext (by
        show ε • v.1 = v.1
        rw [← algebraMap_smul C ε v.1, hε, one_smul])
      rw [hl, hv, smul_extTmul]
      conv_rhs => rw [← hεv, extTmul_smul, smul_extTmul]
      exact congrArg (extTmul _ · v) (by ring)
    | add x y hx hy => rw [map_add, map_add, smul_add, hx, hy]
  rw [← key w, hw, map_zero]

include hin hout hε hsurj hρ hker in
/-- **The embedding.**  The base change to a second chart of a submodule of the push-forward
embeds into the functions on the arrows tensor the graded module, semilinearly along the change
of coordinates. -/
theorem exists_chartEmbedding (hε₂ : algebraMap (U.obj point) C₂ ε₂ = 1)
    (hsurj₂ : Function.Surjective (algebraMap (U.obj point) C₂))
    (L : EquivariantGraded E) (ι : ∀ m, L.piece m ⟶ (pushPoly hE hU ξ G).piece m)
    [∀ m, Mono (ι m)]
    (hact : ∀ m e v, (eval U point).map (ι (m - 2)) (L.act m point ⟨PUnit.unit⟩ e v) =
      (pushPoly hE hU ξ G).act m point ⟨PUnit.unit⟩ e ((eval U point).map (ι m) v))
    {E₂ : Type u} [AddCommGroup E₂] [Module C₂ E₂]
    {e₂ : (eval U point).obj E →ₛₗ[algebraMap (U.obj point) C₂] E₂}
    {F : GradedAction C₂ E₂}
    (f : GradedAction.Hom (L.gradedAction (S := point) ⟨PUnit.unit⟩) F
      (algebraMap (U.obj point) C₂) e₂)
    (hv : ∀ m, (algebraMap (U.obj point) C₂).IsBaseChangeMap (f.app m).toAddMonoidHom)
    (b : Fin n₂ → (eval U point).obj E) (b₂ : Module.Basis (Fin n₂) C₂ E₂)
    (hb : ∀ i, e₂ (b i) = b₂ i) :
    ∃ j : (F.toFamily b₂).Total →+ B ⊗[C] M, Function.Injective j ∧
      ∀ p v, j (p • v) = TwistedTensor.action C B n B M
        (MvPolynomial.eval₂Hom ((Algebra.TensorProduct.includeLeftRingHom).comp σ)
          (fun i => ∑ l, ρ (formPull ξ l (pointCoords hE point (b i))) ⊗ₜ MvPolynomial.X l) p)
        (j v) := by
  classical
  let P := pushPoly hE hU ξ G
  let φ : ∀ m, (eval U point).obj (L.piece m) →+ Extend (inrHom point point) (pieceModule U G m) :=
    fun m => ((eval U point).map (ι m)).hom.toAddMonoidHom
  have hφ : ∀ m (r : U.obj point) v, φ m (r • v) = U.map (inlHom point point) r • φ m v :=
    fun m r v => ((eval U point).map (ι m)).hom.map_smul r v
  let t : ∀ m, (eval U point).obj (L.piece m) →+ B ⊗[C] M := fun m =>
    (toTwistPiece ρ G hout m).comp (φ m)
  have ht : ∀ m (r : U.obj point) v,
      t m (r • v) = σ (algebraMap (U.obj point) C₂ r) • t m v := fun m r v => by
    rw [← hin]
    exact (congrArg (toTwistPiece ρ G hout m) (hφ m r v)).trans (toTwistPiece_smul ρ G hout m _ _)
  have hf : ∀ m, Function.Surjective (f.app m) := fun m y => by
    have hy : y ∈ Submodule.span C₂ (Set.range (f.app m).toAddMonoidHom) :=
      (hv m).span_range ▸ Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem y hy => exact hy
    | zero => exact ⟨0, map_zero _⟩
    | add p q _ _ hp hq =>
      obtain ⟨x, rfl⟩ := hp
      obtain ⟨x', rfl⟩ := hq
      exact ⟨x + x', map_add _ _ _⟩
    | smul r p _ hp =>
      obtain ⟨x, rfl⟩ := hp
      obtain ⟨r, rfl⟩ := hsurj₂ r
      exact ⟨r • x, map_smulₛₗ _ _ _⟩
  let : Module C₂ (B ⊗[C] M) := Module.compHom _ σ
  have hex : ∀ m, ∃ d : F.obj m →ₗ[C₂] B ⊗[C] M, ∀ v, d (f.app m v) = t m v := fun m =>
    ((hv m).existsUnique (B ⊗[C] M) (t m) fun r v => ht m r v).exists
  choose d' hd using hex
  let d : ∀ m, F.obj m →+ B ⊗[C] M := fun m => (d' m).toAddMonoidHom
  let j : (F.toFamily b₂).Total →+ B ⊗[C] M := DirectSum.toAddMonoid d
  have hj : ∀ m v, j ((F.toFamily b₂).of m (f.app m v)) = t m v := fun m v =>
    (DirectSum.toAddMonoid_of d m (f.app m v)).trans (hd m v)
  refine ⟨j, (injective_iff_map_eq_zero j).2 fun z hz => ?_, fun p v => ?_⟩
  · let c : ℤ → (B ⊗[C] M →+ B ⊗[C] M) := fun m =>
      ((G.component m).lTensor B).toAddMonoidHom
    have hc : ∀ l m (w : Extend (inrHom point point) (pieceModule U G m)),
        c l (toTwistPiece ρ G hout m w) = if l = m then toTwistPiece ρ G hout m w else 0 := by
      intro l m w
      induction w using extend_induction _ with
      | zero => simp only [map_zero, ite_self]
      | tmul a v =>
        rw [toTwistPiece_tmul]
        show ρ a ⊗ₜ G.component l v.1 = _
        rw [G.component_of_mem v.2]
        rcases eq_or_ne l m with rfl | h
        · rw [if_pos rfl, if_pos rfl]
        · rw [if_neg h, if_neg h.symm]
          exact TensorProduct.tmul_zero (R := C) M (ρ a)
      | add x y hx hy =>
        rw [map_add, map_add, hx, hy]
        split_ifs <;> simp
    have hcomp : ∀ l z, c l (j z) =
        d l (DirectSum.component C₂ ℤ (fun m => F.obj m) l z) := fun l z => by
      induction z using F.total_induction b₂ with
      | of m y =>
        obtain ⟨y, rfl⟩ := hf m y
        rw [hj]
        refine (hc l m _).trans (Eq.trans ?_ (congrArg (d l)
          (DirectSum.component.of (R := C₂) (M := fun m => F.obj m) (i := l) (j := m)
            (f.app m y)).symm))
        split_ifs with h h' h'
        · subst h; exact (hd _ y).symm
        · exact absurd h.symm h'
        · exact absurd h'.symm h
        · rw [map_zero]
      | add x y hx hy => rw [map_add, map_add, hx, hy, ← map_add (d l)]; rfl
    refine DirectSum.ext_component (R := C₂) fun l => ?_
    obtain ⟨y, hy⟩ := hf l (DirectSum.component C₂ ℤ (fun m => F.obj m) l z)
    have h0 : t l y = 0 := by
      rw [← hd, hy]
      exact (hcomp l z).symm.trans ((congrArg (c l) hz).trans (map_zero _))
    have h1 : φ l (ε₂ • y) = 0 :=
      (hφ l ε₂ y).trans (eq_zero_of_toTwistPiece_eq_zero ρ G hout ε ε₂ hε hsurj hρ hker l _ h0)
    have h2 : ε₂ • y = 0 :=
      injective_eval_map (ι l) point (h1.trans (map_zero ((eval U point).map (ι l)).hom).symm)
    have h3 := congrArg (f.app l) h2
    rw [map_smulₛₗ, hε₂, one_smul, map_zero, hy] at h3
    exact h3.trans (map_zero (DirectSum.component C₂ ℤ (fun m => F.obj m) l)).symm
  · induction p using MvPolynomial.induction_on generalizing v with
    | C c =>
      rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
        Algebra.TensorProduct.includeLeftRingHom_apply, ← MvPolynomial.algebraMap_eq,
        IsScalarTower.algebraMap_smul]
      have hs : ∀ w : B ⊗[C] M, TwistedTensor.action C B n B M (σ c ⊗ₜ 1) w = σ c • w :=
        fun w => by
          induction w using TensorProduct.induction_on with
          | zero => rw [map_zero, smul_zero]
          | tmul a v => rw [TwistedTensor.action_tmul, one_smul, TensorProduct.smul_tmul']
          | add x y hx hy => rw [map_add, smul_add, hx, hy]
      rw [hs]
      obtain ⟨r, rfl⟩ := hsurj₂ c
      induction v using F.total_induction b₂ with
      | of m y =>
        obtain ⟨y, rfl⟩ := hf m y
        rw [← map_smul, ← map_smulₛₗ, hj, hj]
        exact ht m r y
      | add x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy]
    | add p q hp hq => rw [add_smul, map_add, map_add, map_add, LinearMap.add_apply, hp, hq]
    | mul_X p i hp =>
      rw [mul_smul, map_mul, map_mul, Module.End.mul_apply, hp]
      refine congrArg _ ?_
      rw [MvPolynomial.eval₂Hom_X']
      clear hp p
      induction v using F.total_induction b₂ with
      | of m y =>
        obtain ⟨y, rfl⟩ := hf m y
        rw [GradedFamily.X_smul_of]
        show j ((F.toFamily b₂).of (m - 2) (F.act m (b₂ i) (f.app m y))) = _
        rw [← hb, ← f.app_act, hj, hj]
        show toTwistPiece ρ G hout (m - 2) (φ (m - 2) (L.act m point _ (b i) y)) = _
        rw [show φ (m - 2) (L.act m point ⟨PUnit.unit⟩ (b i) y) = _ from hact m (b i) y]
        exact toTwistPiece_pairing ξ ρ G hout m (pointCoords hE point (b i)) (φ m y)
      | add x y hx hy => rw [smul_add, map_add, map_add, map_add, hx, hy]

end DerivedGeometry.SupportConditions

end
