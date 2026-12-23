import Canon.Bridge.Proofs.SpinModular.Pair.Meridian
import Canon.Bridge.Proofs.SpinModular.Pair.SphereFormula
import Canon.Bridge.Proofs.SpinModular.Pair.UnitLoop
import Canon.Other.Proofs.Lemmas.Category.Modular.Orthogonality
import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.SelectComponents
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianExists
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ShrinkTube

/-!
# Deleting components with their meridians

In a modular category some components of a link with open tubes, together with meridians of theirs
framed along them, all in the Kirby colour, are deleted from beside a graph of loops off those
tubes for the dimension of the category each.

## Main results

* `Canon.RibbonValue.kirbyValue_eq_sum_select`
* `Canon.RibbonValue.kirbyValue_eq_pow_mul_of_meridianPairs`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Function Real
open scoped Manifold ContDiff

namespace Canon.RibbonValue

open Skein.RibbonLevel
open Skein.Encircled (side)
open CylinderProfile (point)

universe w v u

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsModularCategory k C] [HasScalarEnd_o k (𝟙_ C)]
  [∀ s : SimpleClass C, HasScalarEnd_o k s.rep] [Fintype (SimpleClass C)]

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsModularCategory k C]
  [∀ s : SimpleClass C, HasScalarEnd_o k s.rep] in
/-- Kirby coloured components may be summed over in two groups. -/
theorem kirbyValue_eq_sum_select (R : ClosedGraph C) (L : SpatialFramedLink) {p q : ℕ}
    (f : Fin p ↪ Fin L.numComponents) (g : Fin q ↪ Fin L.numComponents)
    (h : Bijective (Sum.elim f g)) (hd : Disjoint L.toFramedLink.image R.1.image) :
    ∃ hd' : Disjoint (L.selectComponents f).toFramedLink.image R.1.image,
      Disjoint (L.selectComponents g).toFramedLink.image R.1.image ∧
      valueWithLoops k R L.toFramedLink (fun s : SimpleClass C => s.rep)
          (fun _ s => qdim k s.rep) =
        ∑ c : Fin p → SimpleClass C, (∏ i, qdim k (c i).rep) *
          valueWithLoops k (withLoops R (L.selectComponents f).toFramedLink
            ((fun s : SimpleClass C => s.rep) ∘ c) hd') (L.selectComponents g).toFramedLink
            (fun s : SimpleClass C => s.rep) (fun _ s => qdim k s.rep) := by
  let e : Fin L.toFramedLink.numComponents ≃
      Fin (L.selectComponents f).toFramedLink.numComponents ⊕
        Fin (L.selectComponents g).toFramedLink.numComponents := (Equiv.ofBijective _ h).symm
  have hb : ∀ i, L.toFramedLink.band i = Sum.elim (L.selectComponents f).toFramedLink.band
      (L.selectComponents g).toFramedLink.band (e i) := fun i => by
    obtain ⟨i, rfl⟩ := e.symm.surjective i
    rw [e.apply_symm_apply]
    cases i <;> rfl
  have hsplit := hd
  rw [FramedLink.image_eq_union e hb, disjoint_union_left] at hsplit
  refine ⟨hsplit.1, hsplit.2, Eq.trans ?_ (valueWithLoops_eq_sum e hb hsplit.1 hsplit.2
    (fun s : SimpleClass C => s.rep) (fun _ s => qdim k s.rep) fun _ s => qdim k s.rep)⟩
  refine congrArg (valueWithLoops k R L.toFramedLink _) (funext fun i => ?_)
  cases e i <;> rfl

omit [IsAlgClosed k] in
/-- A component in the Kirby colour with a meridian framed along it in the Kirby colour. -/
private theorem kirbyValue_pair {T : Link} {τ : Fin T.numComponents → ℝ × ℂ → E3}
    (h : T.IsOpenTubeFamily τ) (i : Fin T.numComponents) (R : ClosedGraph C)
    (hE : R.1.numEdges = 0) (hP : R.1.numCoupons = 0) (hR : ∀ q, τ i q ∉ R.1.image)
    (L : SpatialFramedLink) (a b : Fin L.numComponents) (hab : ∀ j, j = a ∨ j = b) (hne : a ≠ b)
    (hcore : ∀ t, L.curve a t = T.curve i t)
    (hmer : ∀ t, L.curve b t = τ i (0, unitPoint t))
    (hframe : ∀ t, L.framing b t = fderiv ℝ (τ i) (0, unitPoint t) ((2 * π)⁻¹, 0)) :
    valueWithLoops k R L.toFramedLink (fun s : SimpleClass C => s.rep)
      (fun _ s => qdim k s.rep) = sphericalDim k C * value k R := by
  classical
  have hd : Disjoint L.toFramedLink.image R.1.image := by
    rw [L.toFramedLink_image_eq]
    refine disjoint_left.2 fun x hx => ?_
    obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hx
    rcases hab j with rfl | rfl
    exacts [(hcore t).trans (h.core i t).symm ▸ hR _, hmer t ▸ hR _]
  obtain ⟨hdD, hdm, hsum⟩ := kirbyValue_eq_sum_select (k := k) R L
    (p := 1) (q := 1) ⟨fun _ => a, fun _ _ _ => Subsingleton.elim _ _⟩
    ⟨fun _ => b, fun _ _ _ => Subsingleton.elim _ _⟩
    ⟨by
      rintro (x | x) (y | y) hxy
      · rw [Subsingleton.elim x y]
      · exact absurd hxy hne
      · exact absurd hxy.symm hne
      · rw [Subsingleton.elim x y],
    fun j => (hab j).elim (fun e => ⟨.inl 0, e.symm⟩) fun e => ⟨.inr 0, e.symm⟩⟩ hd
  set D := L.selectComponents ⟨fun _ : Fin 1 => a, fun _ _ _ => Subsingleton.elim _ _⟩
  set m := L.selectComponents ⟨fun _ : Fin 1 => b, fun _ _ _ => Subsingleton.elim _ _⟩
  obtain ⟨ε, hε, hdet⟩ := h.exists_det_pos i
  obtain ⟨hloc, hinj, hor, hmem, haxis⟩ :=
    h.axisChart_tube i (show ε ≠ 0 by rcases hε with rfl | rfl <;> norm_num) hdet
  set φ : E3 → E3 := fun x => τ i (arctan (x 2) / (2 * π), ⟨x 0, ε * x 1⟩)
  let o : Bool := decide (ε = 1)
  have hpoint : ∀ u z : ℝ, (⟨point o (2 * π * u) z 0, ε * point o (2 * π * u) z 1⟩ : ℂ) =
      unitPoint u := fun u z => by
    have hu : unitPoint u = ⟨cos (2 * π * u), sin (2 * π * u)⟩ := by
      rw [unitPoint, Circle.coe_exp]
      exact Complex.ext (Complex.exp_ofReal_mul_I_re _) (Complex.exp_ofReal_mul_I_im _)
    rw [hu]
    rcases hε with rfl | rfl <;>
      simp [o, point, side, show ¬((-1 : ℝ) = 1) by norm_num]
  have hφp : ∀ u, φ (point o (2 * π * u) 0) = τ i (0, unitPoint u) := fun u => by
    show τ i (arctan (point o (2 * π * u) 0 2) / (2 * π), _) = _
    rw [hpoint]
    simp [point]
  have himD : D.toFramedLink.image = range (T.curve i) := by
    rw [D.toFramedLink_image_eq]
    ext x
    refine ⟨fun hx => ?_, fun ⟨t, ht⟩ => mem_iUnion.2 ⟨(0 : Fin 1), t, (hcore t).trans ht⟩⟩
    obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hx
    exact ⟨t, (hcore t).symm⟩
  have hterm : ∀ c : Fin 1 → SimpleClass C,
      valueWithLoops k (withLoops R D.toFramedLink ((fun s : SimpleClass C => s.rep) ∘ c) hdD)
          m.toFramedLink (fun s : SimpleClass C => s.rep) (fun _ s => qdim k s.rep) =
        (if Nonempty ((c 0).rep ≅ 𝟙_ C) then sphericalDim k C else 0) *
          value k (withLoops R D.toFramedLink ((fun s : SimpleClass C => s.rep) ∘ c) hdD) := by
    intro c
    let S := withLoops R D.toFramedLink ((fun s : SimpleClass C => s.rep) ∘ c) hdD
    let α : S.1.Strand := .inl (Fin.castAdd R.1.numLoops (0 : Fin 1))
    have him : S.1.image = range (T.curve i) ∪ R.1.image := by rw [image_withLoops, himD]
    have hax : ∀ x, φ x ∈ S.1.image ↔ x 0 = 0 ∧ x 1 = 0 := fun x => by
      rw [him]
      refine ⟨?_, fun hx => .inl ⟨arctan (x 2) / (2 * π), ?_⟩⟩
      · rintro (⟨t, ht⟩ | hx)
        · exact (hmem x).1 (mem_iUnion.2 ⟨i, t, ht⟩)
        · exact absurd hx (hR _)
      · rw [← haxis]
        refine congrArg φ ?_
        ext j; fin_cases j <;> simp [hx.1, hx.2]
    refine valueWithLoops_meridian S (show 0 + R.1.numEdges = 0 by rw [hE])
      (show 0 + R.1.numCoupons = 0 by rw [hP]) α (c 0) ?_ o m rfl hloc hinj hor hax
      (s := fun z => arctan z / (2 * π)) (.inl (arctan_strictMono.div_const two_pi_pos))
      (by fun_prop) (fun z => mem_univ _) (fun z => ?_) (fun j u => ?_) one_ne_zero
      (fun j u => ?_) ?_
    · exact Fin.append_left ((fun s : SimpleClass C => s.rep) ∘ c) R.1.loopColour (0 : Fin 1)
    · refine (haxis z).trans ?_
      refine (hcore _).symm.trans ?_
      exact (congrArg Bundle.TotalSpace.proj
        (congrFun (Fin.append_left D.toFramedLink.band R.1.loop (0 : Fin 1)) _)).symm
    · rw [hφp]
      exact hmer u
    · refine (hframe u).trans ?_
      rw [one_smul]
      set p := point o (2 * π * u) 0
      have h1 : HasDerivAt (fun t : ℝ => (arctan t / (2 * π), (unitPoint u : ℂ)))
          ((2 * π)⁻¹, 0) 0 := by
        simpa using ((hasDerivAt_arctan 0).div_const (2 * π)).prodMk
          (hasDerivAt_const (0 : ℝ) (unitPoint u : ℂ))
      have h2 : HasDerivAt (fun t : ℝ => p + t • EuclideanSpace.single 2 1)
          (EuclideanSpace.single 2 1 : E3) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
          (EuclideanSpace.single 2 1 : E3)).const_add p
      have h3 := ((h.smooth i).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
      have h4 := ((hloc p).mdifferentiableAt
        (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
        (0 : ℝ) h2 (by simp)
      refine (Eq.trans ?_ (h3.unique (h4.congr_of_eventuallyEq ?_)))
      · simp
      · refine .of_forall fun t => ?_
        show τ i (_, _) = τ i (_, _)
        have : (⟨(p + t • EuclideanSpace.single 2 1 : E3) 0,
            ε * (p + t • EuclideanSpace.single 2 1 : E3) 1⟩ : ℂ) = unitPoint u := by
          simp [p, hpoint]
        rw [this]
        simp [p, point]
    · rw [him, m.toFramedLink_image_eq]
      refine disjoint_left.2 fun x hx hx' => ?_
      obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hx
      have hx₀ : τ i (0, unitPoint t) ∈ range (T.curve i) ∪ R.1.image := hmer t ▸ hx'
      rcases hx₀ with ⟨s, hs⟩ | hx₀
      · rw [← h.core] at hs
        exact Circle.coe_ne_zero _ (h.eq_imp i i _ _ hs).2.1.symm
      · exact hR _ hx₀
  rw [hsum, Finset.sum_eq_single (fun _ => unitClass k C)]
  · obtain ⟨e₀⟩ := nonempty_unitClass_iso (k := k) (C := C)
    rw [hterm, if_pos ⟨e₀⟩, Fin.prod_univ_one, qdim_unitClass, one_mul]
    exact congrArg (_ * ·) (value_withLoops_unit R hE hP D.toFramedLink e₀ hdD)
  · intro c _ hc
    rw [hterm, if_neg, zero_mul, mul_zero]
    rintro ⟨e₁⟩
    exact hc (funext fun j => by
      rw [Subsingleton.elim j 0]
      exact SimpleClass.eq_of_iso (e₁ ≪≫ (nonempty_unitClass_iso (k := k)).some.symm))
  · simp

omit [IsAlgClosed k] in
/-- **Deletion.** Components of a link with open tubes and meridians framed along them, all in the
Kirby colour, give the dimension of the category each beside a graph of loops off those tubes. -/
theorem kirbyValue_eq_pow_mul_of_meridianPairs {T : Link}
    {τ : Fin T.numComponents → ℝ × ℂ → E3} (h : T.IsOpenTubeFamily τ) {n : ℕ}
    (ι : Fin n → Fin T.numComponents) (hι : Function.Injective ι) (R : ClosedGraph C)
    (hE : R.1.numEdges = 0) (hP : R.1.numCoupons = 0) (hR : ∀ j q, τ (ι j) q ∉ R.1.image)
    (L : SpatialFramedLink) (e : Fin n ⊕ Fin n ≃ Fin L.numComponents)
    (hcore : ∀ j t, L.curve (e (.inl j)) t = T.curve (ι j) t)
    (hmer : ∀ j t, L.curve (e (.inr j)) t = τ (ι j) (0, unitPoint t))
    (hframe : ∀ j t,
      L.framing (e (.inr j)) t = fderiv ℝ (τ (ι j)) (0, unitPoint t) ((2 * π)⁻¹, 0)) :
    valueWithLoops k R L.toFramedLink (fun s : SimpleClass C => s.rep)
      (fun _ s => qdim k s.rep) = sphericalDim k C ^ n * value k R := by
  induction n generalizing R L with
  | zero =>
    rw [valueWithLoops_of_numComponents_eq_zero (L := L.toFramedLink)
      (show L.numComponents = 0 by simpa using (Fintype.card_congr e).symm)]
    simp
  | succ n ih =>
    -- every component lies in a tube
    have htube : ∀ i t, ∃ j q, L.curve i t = τ (ι j) q ∧
        (i = e (.inl j) ∨ i = e (.inr j)) := fun i t => by
      obtain ⟨j | j, rfl⟩ := e.surjective i
      exacts [⟨j, _, (hcore j t).trans (h.core _ t).symm, .inl rfl⟩,
        ⟨j, _, hmer j t, .inr rfl⟩]
    have hd : Disjoint L.toFramedLink.image R.1.image := by
      rw [L.toFramedLink_image_eq]
      refine disjoint_left.2 fun x hx => ?_
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨j, q, hq, -⟩ := htube i t
      exact hq ▸ hR j q
    let s : Fin n ⊕ Fin n ↪ Fin L.numComponents :=
      ⟨fun x => e (x.map Fin.succ Fin.succ), e.injective.comp
        ((Fin.succ_injective n).sumMap (Fin.succ_injective n))⟩
    let p : Fin 1 ⊕ Fin 1 ↪ Fin L.numComponents :=
      ⟨fun x => e (x.map (fun _ => 0) fun _ => 0), e.injective.comp
        (Function.Injective.sumMap (fun _ _ _ => Subsingleton.elim _ _)
          fun _ _ _ => Subsingleton.elim _ _)⟩
    have hbij : Bijective (Sum.elim (finSumFinEquiv.symm.toEmbedding.trans s)
        (finSumFinEquiv.symm.toEmbedding.trans p)) := by
      constructor
      · rintro (x | x) (y | y) hxy <;>
          simp only [Sum.elim_inl, Sum.elim_inr, Embedding.trans_apply, s, p,
            Embedding.coeFn_mk] at hxy
        · exact congrArg Sum.inl (finSumFinEquiv.symm.injective
            (((Fin.succ_injective n).sumMap (Fin.succ_injective n)) (e.injective hxy)))
        · have := e.injective hxy
          revert this
          rcases finSumFinEquiv.symm x with a | a <;> rcases finSumFinEquiv.symm y with b | b <;>
            simp [Fin.succ_ne_zero]
        · have := e.injective hxy
          revert this
          rcases finSumFinEquiv.symm x with a | a <;> rcases finSumFinEquiv.symm y with b | b <;>
            simp [(Fin.succ_ne_zero _).symm]
        · exact congrArg Sum.inr (finSumFinEquiv.symm.injective ((Function.Injective.sumMap
            (fun _ _ _ => Subsingleton.elim _ _) fun _ _ _ => Subsingleton.elim _ _)
            (e.injective hxy)))
      · intro i
        obtain ⟨j | j, rfl⟩ := e.surjective i <;>
          rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
        exacts [⟨.inr (finSumFinEquiv (.inl 0)),
            congrArg (fun x => e (Sum.map _ _ x)) (finSumFinEquiv.symm_apply_apply (.inl 0))⟩,
          ⟨.inl (finSumFinEquiv (.inl j)),
            congrArg (fun x => e (Sum.map _ _ x)) (finSumFinEquiv.symm_apply_apply (.inl j))⟩,
          ⟨.inr (finSumFinEquiv (.inr 0)),
            congrArg (fun x => e (Sum.map _ _ x)) (finSumFinEquiv.symm_apply_apply (.inr 0))⟩,
          ⟨.inl (finSumFinEquiv (.inr j)),
            congrArg (fun x => e (Sum.map _ _ x)) (finSumFinEquiv.symm_apply_apply (.inr j))⟩]
    obtain ⟨hd₁, -, hsum⟩ := kirbyValue_eq_sum_select (k := k) R L
      (p := n + n) (q := 1 + 1) (finSumFinEquiv.symm.toEmbedding.trans s)
      (finSumFinEquiv.symm.toEmbedding.trans p) hbij hd
    set A := L.selectComponents (finSumFinEquiv.symm.toEmbedding.trans s)
    set B := L.selectComponents (finSumFinEquiv.symm.toEmbedding.trans p)
    have hA : valueWithLoops k R A.toFramedLink (fun s : SimpleClass C => s.rep)
        (fun _ s => qdim k s.rep) = sphericalDim k C ^ n * value k R :=
      ih (fun j => ι j.succ) (hι.comp (Fin.succ_injective n)) R hE hP (fun j => hR j.succ) A
        finSumFinEquiv
        (fun j t => by
          show L.curve (s (finSumFinEquiv.symm (finSumFinEquiv (.inl j)))) t = _
          rw [Equiv.symm_apply_apply]; exact hcore j.succ t)
        (fun j t => by
          show L.curve (s (finSumFinEquiv.symm (finSumFinEquiv (.inr j)))) t = _
          rw [Equiv.symm_apply_apply]; exact hmer j.succ t)
        (fun j t => by
          show L.framing (s (finSumFinEquiv.symm (finSumFinEquiv (.inr j)))) t = _
          rw [Equiv.symm_apply_apply]; exact hframe j.succ t)
    rw [valueWithLoops_of_disjoint hd₁] at hA
    rw [hsum, pow_succ', mul_assoc, ← hA, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hoff : ∀ q, τ (ι 0) q ∉
        (withLoops R A.toFramedLink ((fun s : SimpleClass C => s.rep) ∘ c)
          hd₁).1.image := fun q => by
      rw [image_withLoops, A.toFramedLink_image_eq]
      rintro (hq | hq)
      · obtain ⟨i, t, hit⟩ := mem_iUnion.1 hq
        obtain ⟨j, q', hq', hi⟩ := htube (s (finSumFinEquiv.symm i)) t
        obtain ⟨j', hj'⟩ : ∃ j' : Fin n, j = j'.succ := by
          have key : ∀ x, (s x = e (.inl j) ∨ s x = e (.inr j)) → ∃ j' : Fin n, j = j'.succ := by
            rintro (a | a) (hi | hi)
            exacts [⟨a, (Sum.inl_injective (e.injective hi)).symm⟩,
              absurd (e.injective hi) Sum.inl_ne_inr, absurd (e.injective hi) Sum.inr_ne_inl,
              ⟨a, (Sum.inr_injective (e.injective hi)).symm⟩]
          exact key _ hi
        have := (h.eq_imp _ _ _ _ (hq'.symm.trans hit)).1
        exact Fin.succ_ne_zero j' (hj' ▸ hι this)
      · exact hR 0 q hq
    refine (congrArg (_ * ·) (kirbyValue_pair (k := k) h (ι 0) (withLoops R A.toFramedLink _ hd₁)
      (show 0 + R.1.numEdges = 0 by rw [hE]) (show 0 + R.1.numCoupons = 0 by rw [hP]) hoff
      B (finSumFinEquiv (.inl 0)) (finSumFinEquiv (.inr 0))
      (fun j => by
        obtain ⟨x | x, rfl⟩ := finSumFinEquiv.surjective j <;> rw [Subsingleton.elim x 0]
        exacts [.inl rfl, .inr rfl])
      (finSumFinEquiv.injective.ne (by simp))
      (fun t => by
        show L.curve (p (finSumFinEquiv.symm (finSumFinEquiv (.inl 0)))) t = _
        rw [Equiv.symm_apply_apply]; exact hcore 0 t)
      (fun t => by
        show L.curve (p (finSumFinEquiv.symm (finSumFinEquiv (.inr 0)))) t = _
        rw [Equiv.symm_apply_apply]; exact hmer 0 t)
      (fun t => by
        show L.framing (p (finSumFinEquiv.symm (finSumFinEquiv (.inr 0)))) t = _
        rw [Equiv.symm_apply_apply]; exact hframe 0 t))).trans (mul_left_comm _ _ _)

end Canon.RibbonValue

end
