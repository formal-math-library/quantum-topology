/-
Tests for the quarter turn of the vacuum circle.
-/
import Canon.FieldTheoryResults.ConformalNets.QuarterRotation
import Canon.FieldTheoryResults.ConformalNets.QuarterRotation.Moebius.Sanity
import Canon.Lemmas.FieldTheoryResults.ConformalNets.QuarterRotation

/-!
# Tests for the quarter turn of the vacuum circle

* There is exactly one quarter turn between given standard forms. It is natural in isomorphisms of
  nets.
* It turns the left action of the gluing interval into the action of the white half circle, and the
  right action into that of the black half circle.
* For the trivial net it is the canonical unitary that scales the gluing interval to the upper half
  circle; for the Fock net it is not.
-/

noncomputable section

namespace FieldTheoryResults.ConformalNets.QuarterRotationTests

open ConformalNet VonNeumannAlgebra MoebiusTests

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

variable {B : Net} {S : StandardForm (B.alg gluingInterval).alg}
  {T : StandardForm (B.alg upperHalf).alg} {W : S.space ≃ₗᵢ[ℂ] T.space}

/-! ### Existence and uniqueness -/

/-- **There is exactly one quarter turn.** -/
theorem existsUnique_isQuarterRotation (hB : B.IsConformal)
    (S : StandardForm (B.alg gluingInterval).alg) (T : StandardForm (B.alg upperHalf).alg) :
    ∃! W, IsQuarterRotation S T W :=
  existsUnique_of_exists_of_unique (exists_isQuarterRotation hB S T) fun _ _ h h' => h.unique hB h'

/-- **Isomorphisms of nets carry the quarter turn to the quarter turn.** -/
theorem natural {A : Net} (hA : A.IsConformal) {S' : StandardForm (A.alg gluingInterval).alg}
    {T' : StandardForm (A.alg upperHalf).alg} {W' : S'.space ≃ₗᵢ[ℂ] T'.space}
    (h' : IsQuarterRotation S' T' W') (h : IsQuarterRotation S T W) {α : NetIso A B}
    {V : S'.space ≃ₗᵢ[ℂ] S.space} (hV : IsCanonicalUnitary S' S (α.hom gluingInterval) V)
    {V' : T'.space ≃ₗᵢ[ℂ] T.space} (hV' : IsCanonicalUnitary T' T (α.hom upperHalf) V')
    (v : S'.space) : V' (W' v) = W (V v) :=
  h'.natural hA h hV hV' v

/-! ### What acts where -/

/-- The action of an interval is that of its image under an isomorphism of intervals. -/
theorem isArcAction_map {K K' : Interval} (φ : Interval.Emb K K') (φ' : Interval.Emb K' K)
    (h : ∀ t, φ' (φ t) = t) {f g : ℝ → ℝ} (hg : ∀ t : K'.carrier, g t = f (φ' t))
    {x : (B.alg K).Elements} {a : T.space →L[ℂ] T.space} (ha : IsArcAction T f x a) :
    IsArcAction T g (B.map φ x) a := by
  obtain ⟨k, n, hk⟩ := ha
  refine ⟨k.comp φ', n, ?_⟩
  rw [← B.map_comp, B.map_congr (f := (k.comp φ').comp φ) (g := k) fun t =>
    congrArg (fun s => (k s : ℝ)) (h t)]
  exact hk.imp (fun hk => ⟨fun t => (hk.1 _).trans (by rw [hg]), hk.2⟩)
    fun hk => ⟨fun t => (hk.1 _).trans (by rw [hg]), hk.2⟩

/-- **The left action of the gluing interval becomes that of the white half circle.** -/
theorem apply_rep (h : IsQuarterRotation S T W) {K : Interval} {e : Interval.Emb K gluingInterval}
    (he : ∀ t, (e t : ℝ) = t) {x : (B.alg K).Elements} {a : T.space →L[ℂ] T.space}
    (ha : IsArcAction T (fun t => 3 / 2 * t - 1) x a) (v : S.space) :
    W (S.rep (B.map e x) v) = a (W v) := by
  obtain ⟨U, q, s, σ, Z, ⟨hU, hq⟩, ⟨hs, hσ⟩, hZ, hW⟩ := h
  let K' : Interval := ⟨3 / 2 * K.lo, 3 / 2 * K.hi, by linarith [K.lt]⟩
  let φ : Interval.Emb K K' := Interval.Emb.ofFun (fun t => 3 / 2 * t)
    (contDiff_const.mul contDiff_id) (fun t _ => by simp) fun t ht =>
      ⟨mul_le_mul_of_nonneg_left ht.1 (by norm_num), mul_le_mul_of_nonneg_left ht.2 (by norm_num)⟩
  let φ' : Interval.Emb K' K := Interval.Emb.ofFun (fun t => 2 / 3 * t)
    (contDiff_const.mul contDiff_id) (fun t _ => by simp) fun t ht =>
      ⟨by linarith [ht.1, show K'.lo = 3 / 2 * K.lo from rfl],
        by linarith [ht.2, show K'.hi = 3 / 2 * K.hi from rfl]⟩
  have hφ : ∀ t, φ' (φ t) = t := fun t => Subtype.ext (by
    show 2 / 3 * (3 / 2 * (t : ℝ)) = t
    ring)
  have hφ' : ∀ t : K'.carrier, 3 / 2 * (φ' t : ℝ) = t := fun t => by
    show 3 / 2 * (2 / 3 * (t : ℝ)) = t
    ring
  have hx : σ (B.map e x) = B.map (s.comp e) x := (hσ _).trans (B.map_comp s e x).symm
  refine ((hW _).trans (congrArg (U q) (hZ.1 _ v))).trans (Eq.trans ?_ (congrArg a (hW v).symm))
  refine hU.2 q (B.map φ x) _ _ (isArcAction_map φ φ' hφ (f := fun t => 3 / 2 * t)
    (fun t => (hφ' t).symm) ⟨s.comp e, 0, .inl ⟨fun t => ?_, congrArg T.rep hx⟩⟩)
      (isArcAction_map φ φ' hφ (fun t => ?_) ha) _
  · show (s (e t) : ℝ) = _
    rw [hs, he]
    simp
  · rw [hq, hφ']

/-- **The right action of the gluing interval becomes that of the black half circle.** -/
theorem apply_right (h : IsQuarterRotation S T W) {K : Interval}
    {e : Interval.Emb K gluingInterval} (he : ∀ t, (e t : ℝ) = t) {x : (B.alg K).Elements}
    {a : T.space →L[ℂ] T.space} (ha : IsArcAction T (fun t => 1 - 3 / 2 * t) x a) (v : S.space) :
    W ((S.right (B.map e x)).unop v) = a (W v) := by
  obtain ⟨U, q, s, σ, Z, ⟨hU, hq⟩, ⟨hs, hσ⟩, hZ, hW⟩ := h
  let K' : Interval := ⟨2 - 3 / 2 * K.hi, 2 - 3 / 2 * K.lo, by linarith [K.lt]⟩
  let φ : Interval.Emb K K' := Interval.Emb.ofFun (fun t => 2 - 3 / 2 * t)
    (contDiff_const.sub (contDiff_const.mul contDiff_id)) (fun t _ => by simp) fun t ht =>
      ⟨by linarith [ht.2, show K'.lo = 2 - 3 / 2 * K.hi from rfl],
        by linarith [ht.1, show K'.hi = 2 - 3 / 2 * K.lo from rfl]⟩
  let φ' : Interval.Emb K' K := Interval.Emb.ofFun (fun t => 2 / 3 * (2 - t))
    (contDiff_const.mul (contDiff_const.sub contDiff_id)) (fun t _ => by simp) fun t ht =>
      ⟨by linarith [ht.2, show K'.hi = 2 - 3 / 2 * K.lo from rfl],
        by linarith [ht.1, show K'.lo = 2 - 3 / 2 * K.hi from rfl]⟩
  have hφ : ∀ t, φ' (φ t) = t := fun t => Subtype.ext (by
    show 2 / 3 * (2 - (2 - 3 / 2 * (t : ℝ))) = t
    ring)
  have hφ' : ∀ t : K'.carrier, 3 / 2 * (φ' t : ℝ) = 2 - t := fun t => by
    show 3 / 2 * (2 / 3 * (2 - (t : ℝ))) = 2 - t
    ring
  have hx : σ (B.map e x) = B.map (s.comp e) x := (hσ _).trans (B.map_comp s e x).symm
  refine ((hW _).trans (congrArg (U q) (hZ.right _ v))).trans
    (Eq.trans ?_ (congrArg a (hW v).symm))
  refine hU.2 q (B.map φ x) _ _ (isArcAction_map φ φ' hφ (f := fun t => 2 - 3 / 2 * t)
    (fun t => ?_) ⟨s.comp e, 0, .inr ⟨fun t => ?_, congrArg (fun y => (T.right y).unop) hx⟩⟩)
      (isArcAction_map φ φ' hφ (fun t => ?_) ha) _
  · rw [hφ', sub_sub_cancel]
    rfl
  · show (s (e t) : ℝ) = _
    rw [hs, he]
    simp
  · rw [hq, hφ']
    ring

/-! ### Examples -/

/-- For the trivial net the canonical unitary of the scaling is the quarter turn. -/
theorem isQuarterRotation_trivial {S : StandardForm (Net.trivial.alg gluingInterval).alg}
    {T : StandardForm (Net.trivial.alg upperHalf).alg} {W : S.space ≃ₗᵢ[ℂ] T.space}
    {σ : NormalStarAlgHom (Net.trivial.alg gluingInterval).alg (Net.trivial.alg upperHalf).alg}
    (hσ : ∀ x, σ x = Net.trivial.map (Interval.affine gluingInterval upperHalf) x)
    (h : IsCanonicalUnitary S T σ W) : IsQuarterRotation S T W :=
  ⟨1, ⟨_, addRight_mem_moebiusCover (-1)⟩, Interval.affine gluingInterval upperHalf, σ, W,
    ⟨isMoebiusRepresentation_trivial T, fun t => (sub_eq_add_neg t 1).symm⟩,
    ⟨coe_affine_gluingInterval, hσ⟩, h, fun _ => rfl⟩

/-- **For the Fock net it is not**: its quarter turn turns. -/
theorem not_isCanonicalUnitary
    {S : StandardForm (FurtherNotions.FockNet.net.alg gluingInterval).alg}
    {T : StandardForm (FurtherNotions.FockNet.net.alg upperHalf).alg} {W : S.space ≃ₗᵢ[ℂ] T.space}
    {σ : NormalStarAlgHom (FurtherNotions.FockNet.net.alg gluingInterval).alg
      (FurtherNotions.FockNet.net.alg upperHalf).alg}
    (hσ : ∀ x, σ x = FurtherNotions.FockNet.net.map (Interval.affine gluingInterval upperHalf) x)
    (h : IsQuarterRotation S T W) : ¬ IsCanonicalUnitary S T σ W := fun hW => by
  let K : Interval := ⟨-2 / 3, 0, by norm_num⟩
  let e : Interval.Emb K gluingInterval :=
    Interval.Emb.incl (by norm_num [K, gluingInterval]) (by norm_num [K, gluingInterval])
  let k : Interval.Emb K upperHalf := Interval.Emb.ofFun (fun t => -1 - 3 / 2 * t)
    (contDiff_const.sub (contDiff_const.mul contDiff_id)) (fun t _ => by simp) fun t ht =>
      ⟨show (-1 : ℝ) ≤ _ by linarith [show t ≤ 0 from ht.2],
        show _ ≤ (1 : ℝ) by linarith [show -2 / 3 ≤ t from ht.1]⟩
  obtain ⟨x, y, hxy⟩ := FurtherNotions.FockNet.exists_map_mul_ne
    ((Interval.affine gluingInterval upperHalf).comp e)
  have hx : T.rep (FurtherNotions.FockNet.net.map
      ((Interval.affine gluingInterval upperHalf).comp e) x) =
        (T.right (FurtherNotions.FockNet.net.map k x)).unop := ContinuousLinearMap.ext fun v => by
    obtain ⟨u, rfl⟩ := W.surjective v
    rw [FurtherNotions.FockNet.net.map_comp, ← hσ]
    exact (hW.1 _ u).symm.trans (apply_rep h (fun _ => rfl)
      ⟨k, -1, .inr ⟨fun t => by
        show -1 - 3 / 2 * (t : ℝ) = _
        push_cast
        ring, rfl⟩⟩ u)
  refine hxy (T.rep_injective ?_)
  rw [map_mul, map_mul, hx]
  exact (T.toBimodule.left_right_comm y _).symm

/-- **A real example**: the quarter turn of the Fock net. -/
theorem exists_isQuarterRotation_fockNet
    (S : StandardForm (FurtherNotions.FockNet.net.alg gluingInterval).alg)
    (T : StandardForm (FurtherNotions.FockNet.net.alg upperHalf).alg) :
    ∃ W, IsQuarterRotation S T W :=
  exists_isQuarterRotation FurtherNotions.FockNet.isConformal S T

end FieldTheoryResults.ConformalNets.QuarterRotationTests

end
