/-
The Reshetikhin–Turaev number of the model link of a surface times the circle.
-/
import Canon.Bridge.Proofs.ReshetikhinTuraev.ClosedTrace
import Canon.Bridge.Proofs.TensorCat.RibbonCategory
import Canon.Bridge.Proofs.WRT.StarSurgery.LinkingForm
import Canon.Lemmas.Inertia.QuadraticForm
import Canon.Other.Proofs.Lemmas.Category.Modular.DimensionNonzero
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Modular.FramingChange
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Modular.LinkValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Modular.SlideDiagram
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SeifertModel.ColourSum

/-!
# The model link of a surface times the circle in the Kirby colour

The weighted colour sum of a framed model link of a Seifert manifold is the sum over colourings of
its strands of the closed traces of the word of the model with the twists to the framings.
Without chains the linking matrix vanishes, so for the model of `g` handles the formula of
Reshetikhin and Turaev gives `∑ (D / dim s) ^ (2 g - 2)`.

## Main results

* `Canon.SpatialFramedLink.IsSeifertModel.colouringSum_eq`: the weighted colour sum.
* `Canon.SpatialFramedLink.IsSeifertModel.linkValue_nil`: the number without chains.
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits

universe w v u

attribute [local instance] Abelian.hasFiniteBiproducts

namespace Canon

namespace BraidGroup

variable {n : ℕ} {κ : Type*}

/-- The commutators of the handles are pure and cross any two labels as often positively as
negatively. -/
theorem crossingCount_handlesBraid (f : Fin n → κ) (z : Sym2 κ) :
    ∀ h o : ℕ, o + 2 * h < n →
      toPerm (handlesBraid n h o) = 1 ∧ crossingCount (handlesBraid n h o) f z = 0
  | 0, o, _ => by
    refine ⟨map_one _, ?_⟩
    rw [handlesBraid, ← ofWord_nil, crossingCount_ofWord]
    rfl
  | h + 1, o, ho => by
    obtain ⟨hp, hc⟩ := crossingCount_handlesBraid f z h (o + 2) (by omega)
    obtain ⟨a, ha, -⟩ := WRT.exists_isBand_natBand_sq (s := 0) (t := o + 1) (n := n) (by omega)
      (by omega)
    obtain ⟨b, hb, -⟩ := WRT.exists_isBand_natBand_sq (s := 0) (t := o + 2) (n := n) (by omega)
      (by omega)
    have ha₁ : toPerm (natBand n 0 (o + 1) ^ 2) = 1 := ha ▸ a.2
    have hb₁ : toPerm (natBand n 0 (o + 2) ^ 2) = 1 := hb ▸ b.2
    have hone : crossingCount (1 : BraidGroup n) f z = 0 := by
      rw [← ofWord_nil, crossingCount_ofWord]
      rfl
    have hinv : ∀ c : BraidGroup n, toPerm c = 1 →
        crossingCount c⁻¹ f z = -crossingCount c f z := fun c hc => by
      have := crossingCount_mul c c⁻¹ f z
      rw [mul_inv_cancel, hone, hc, Equiv.Perm.coe_one, Function.comp_id] at this
      linarith
    rw [handlesBraid]
    refine ⟨by simp only [map_mul, map_inv, ha₁, hb₁, hp, inv_one, mul_one], ?_⟩
    simp only [crossingCount_mul, map_mul, map_inv, ha₁, hb₁, inv_one, mul_one,
      Equiv.Perm.coe_one, Function.comp_id, hinv _ ha₁, hinv _ hb₁, hc]
    ring

end BraidGroup

section KirbySum

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsModularCategory k C]
  [∀ s : SimpleClass C, HasScalarEnd_o k s.rep] [Fintype (SimpleClass C)]
  [IsFiniteSemisimpleSpherical k C]

omit [∀ s : SimpleClass C, HasScalarEnd_o k s.rep] in
open BraidLine CableFormula BraidWord ReshetikhinTuraev in
/-- The coloured trace of a word is the closed trace of the word read backwards on the line of
the colours of its strands. -/
theorem BraidWord.endScalar_colouredTrace_eq_lineTrace {n : ℕ}
    (w : List (Fin (n + 1 - 1) × Bool))
    (col : Component w → SimpleClass C) (c : Fin (n + 1) → SimpleClass C)
    (hc : ∀ p, col (Component.mk w p) = c p)
    (htop : top (List.ofFn c) (natLetters w.reverse) = List.ofFn c) :
    TensorCat.endScalar k (braidClosureValue.colouredTrace (TensorCat.otherTwist C)
        (SimpleClass.rep : SimpleClass C → C) w col) =
      lineTrace k SimpleClass.rep (List.ofFn c) (natLetters w.reverse) := by
  have htr : ∀ {X : C} (f : X ⟶ X),
      catTrace f = TensorCat.ribbonTrace (TensorCat.otherTwist C) f := fun f => rfl
  have hmap : top (upEnds c) (natLetters w.reverse) = upEnds c := by
    rw [upEnds_eq_map, top_map, htop]
  have hmap' : top ((List.ofFn c).map fun a => (a, true)) (natLetters w.reverse) =
      (List.ofFn c).map fun a => (a, true) := by rw [top_map, htop]
  rw [lineTrace_eq htop, endScalar_eq_other]
  refine Eq.trans ?_ (closedTrace_map (endObject SimpleClass.rep) (fun a => (a, true)) htop hmap')
  refine Eq.trans ?_ (closedTrace_congr rfl (upEnds_eq_map c) rfl hmap hmap')
  rw [closedTrace, StateSum.traceScalar_apply, htr,
    ribbonTrace_act_upEnds _ _ _ (fun a => biproduct.ι SimpleClass.rep a)
      (fun a => biproduct.π SimpleClass.rep a) (fun a => biproduct.ι_π_self _ a) c w.reverse hmap,
    List.reverse_reverse, braidClosureValue.colouredTrace]
  refine congrArg (fun f => endScalar k (TensorCat.ribbonTrace _ (f ≫ _))) ?_
  exact congrArg (braidClosureValue.tensorPowMap (n + 1)) (funext fun a => by rw [hc])

omit [∀ s : SimpleClass C, HasScalarEnd_o k s.rep] in
open BraidLine CableFormula BraidWord ReshetikhinTuraev in
/-- The Kirby sum of a pure word is the sum over the colours of its strands of the dimensions and
the closed traces of the word read backwards. -/
theorem BraidWord.kirbySum_eq_sum_lineTrace {N : ℕ} (hN : N ≠ 0)
    (w : List (Fin (N - 1) × Bool)) (hw : BraidGroup.toPerm (BraidGroup.ofWord w) = 1)
    (htop : ∀ col : Fin N → SimpleClass C,
      top (List.ofFn col) (natLetters w.reverse) = List.ofFn col) :
    braidClosureValue.kirbySum k (TensorCat.otherTwist C) (SimpleClass.rep : SimpleClass C → C) w =
      ∑ col : Fin N → SimpleClass C, (∏ p, qdim k (col p).rep) *
        lineTrace k SimpleClass.rep (List.ofFn col) (natLetters w.reverse) := by
  classical
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
  have htr : ∀ {X : C} (f : X ⟶ X),
      catTrace f = TensorCat.ribbonTrace (TensorCat.otherTwist C) f := fun f => rfl
  obtain ⟨Ψ, hΨ⟩ := exists_componentEquiv w (id : Fin (n + 1) → Fin (n + 1)) Function.surjective_id
    fun p q => by
      rw [← Braid.track_perm_eq_strandPerm, BraidWord.track, Equiv.Perm.sameCycle_inv, hw]
      simp
  rw [braidClosureValue.kirbySum]
  refine Fintype.sum_equiv (Ψ.arrowCongr (Equiv.refl _)) _ _ fun col => ?_
  set c := Ψ.arrowCongr (Equiv.refl (SimpleClass C)) col with hc
  have hcol : ∀ p, col (Component.mk w p) = c p := fun p => by
    rw [hc, Equiv.arrowCongr_apply, Equiv.coe_refl, Function.id_comp, Function.comp_apply,
      show Ψ.symm p = Component.mk w p from Ψ.symm_apply_eq.2 (hΨ p).symm]
  refine congrArg₂ (· * ·) (Fintype.prod_equiv Ψ _ _ fun x => ?_) ?_
  · rw [show c (Ψ x) = col x by simp [hc], TensorCat.ribbonScalarDim, TensorCat.ribbonDim, ← htr,
      endScalar_eq_other]
    exact congrArg (fun f => endScalar k (leftQuantumTrace f)) (Category.id_comp _)
  exact endScalar_colouredTrace_eq_lineTrace w col c hcol (htop c)

end KirbySum

namespace SpatialFramedLink.IsSeifertModel

open BraidGroup

/-- Without chains the linking matrix of the model vanishes. -/
theorem linkingMatrix_eq_zero {L : SpatialFramedLink} {g : ℕ}
    {e : Fin (seifertStrands [] g) ≃ Fin L.numComponents} (hL : L.IsSeifertModel [] g e) :
    L.linkingMatrix = 0 := by
  classical
  ext i j
  obtain ⟨a, rfl⟩ := e.surjective i
  obtain ⟨b, rfl⟩ := e.surjective j
  rw [Matrix.zero_apply]
  rcases eq_or_ne a b with rfl | hab
  · rw [SpatialFramedLink.linkingMatrix, dif_pos rfl, hL.2]
    rcases hp : (a : ℕ) with _ | p <;> simp [seifertFraming]
  obtain ⟨φ, hφ, hcl⟩ := hL.1
  set F : SpatialFramedLink := ⟨L.toLink, φ, hφ⟩
  have hne : e a ≠ e b := e.injective.ne hab
  have hF : F.linkingMatrix (e a) (e b) = L.linkingMatrix (e a) (e b) := by
    simp only [SpatialFramedLink.linkingMatrix, dif_neg hne]
    rfl
  set z : Sym2 (Fin L.numComponents) := s(e a, e b)
  obtain ⟨w, hw⟩ := ofWord_surjective (seifertBraid [] g)
  rw [← hw] at hcl
  have hsum := hcl.crossingLabelSum_eq (G := pairIndicator z) (pairIndicator_comm z) id
  rw [Function.id_comp, ← crossingCount_ofWord, hw, seifertBraid, chainsBraid, one_mul,
    (crossingCount_handlesBraid _ z g _ (by simp [seifertStrands])).2] at hsum
  have hpick : ∑ j, ∑ l, F.linkingMatrix j l • pairIndicator z j l =
      2 * L.linkingMatrix (e a) (e b) := by
    rw [Finset.sum_eq_add (e a) (e b) hne
      (fun j _ hj => Finset.sum_eq_zero fun l _ => ?_)
      (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)]
    · rw [Finset.sum_eq_single (e b) (fun l _ hl => ?_) (fun h => absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single (e a) (fun l _ hl => ?_) (fun h => absurd (Finset.mem_univ _) h),
        two_mul, ← hF]
      · simp [pairIndicator, z, (F.isSymm_linkingMatrix.apply (e a) (e b))]
      · simp [pairIndicator, z, hl, hne.symm]
      · simp [pairIndicator, z, hl, hne]
    · simp [pairIndicator, z, hj.1, hj.2]
  simp only [id] at hsum
  have h0 := hsum.trans hpick
  omega

/-- Without chains the linking form of the model has no positive and no negative direction. -/
theorem sigma_eq_zero {L : SpatialFramedLink} {g : ℕ}
    {e : Fin (seifertStrands [] g) ≃ Fin L.numComponents} (hL : L.IsSeifertModel [] g e) :
    L.sigmaPos = 0 ∧ L.sigmaNeg = 0 := by
  have h : IntegralForm.realForm L.linkingMatrix = 0 := by
    ext x
    simp [hL.linkingMatrix_eq_zero, IntegralForm.realForm, Matrix.toQuadraticForm']
  rw [SpatialFramedLink.sigmaPos, SpatialFramedLink.sigmaNeg, h]
  exact ⟨QuadraticForm.sigPos_zero _, QuadraticForm.sigNeg_zero _⟩

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsModularCategory k C]
  [∀ s : SimpleClass C, HasScalarEnd_o k s.rep] [Fintype (SimpleClass C)]
  {L : SpatialFramedLink} {g : ℕ}

open BraidLine ReshetikhinTuraev in
/-- **The weighted colour sum of the model without chains.** -/
theorem colouringSum_eq {e : Fin (seifertStrands [] g) ≃ Fin L.numComponents}
    (hL : L.IsSeifertModel [] g e) {m : ℕ}
    {d : SlicedTangle (Fin m) (SlicedTangle.NoCoupon (Fin m)) [] []}
    (hd : d.IsComponentLabelled) (h : d.linkDiagram.RepresentsFramed L) :
    colouringSum k C d hd = ∑ b : SimpleClass C,
      qdim k b.rep ^ 2 * (sphericalDim k C / qdim k b.rep) ^ (2 * g) := by
  classical
  have := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
  obtain ⟨φ, hφ, hcl⟩ := hL.1
  set F : SpatialFramedLink := ⟨L.toLink, φ, hφ⟩ with hF
  obtain ⟨d₀, hd₀⟩ := F.exists_isNumberedDiagram
  obtain ⟨d₁, hd₁⟩ := L.exists_isNumberedDiagram
  rw [colouringSum_eq_of_representsFramed k C hd hd₁.isComponentLabelled h hd₁.representsFramed,
    colouringSum_eq_sum_of_framings (M := L.toLink) (φ := φ) (φ' := L.framing) (hφ := hφ)
      (hφ' := L.isFraming) hd₀ hd₁ hd₁.isComponentLabelled]
  -- the strands lie on different components, all framed zero
  have hfix : toPerm (seifertBraid [] g) = 1 := Equiv.ext fun p =>
    e.injective ((hcl.apply_eq_iff _ _).2 (Equiv.Perm.SameCycle.refl _ _).apply_left)
  have hframe : ∀ i, F.framingNumber i = L.framingNumber i := fun i => by
    obtain ⟨p, rfl⟩ := e.surjective i
    rw [hcl.framingNumber_eq_zero (Equiv.Perm.ext_iff.1 hfix p), hL.2]
    rcases hp : (p : ℕ) with _ | q <;> simp [seifertFraming]
  refine Eq.trans (?_ : _ = colouringSum k C d₀ hd₀.isComponentLabelled) ?_
  · rw [colouringSum]
    refine Finset.sum_congr rfl fun f _ => ?_
    refine congrArg (· * _) ((congrArg (_ * ·) (Finset.prod_eq_one fun i _ => ?_)).trans (mul_one _))
    rw [hframe]
    exact (congrArg (_ ^ ·) (sub_self _)).trans (zpow_zero _)
  obtain ⟨w, hw, hwl⟩ := exists_word_seifertBraid [] g
  rw [← kirbySum_eq_colouringSum k (TensorCat.otherTwist C) (fun f => rfl)
    (SimpleClass.rep : SimpleClass C → C) (Equiv.refl _) (fun i => ⟨Iso.refl _⟩) w
    (hw.symm ▸ hcl.isFramedClosure) d₀ hd₀.isComponentLabelled hd₀.representsFramed]
  have hJ := isSplittingFamily_simpleRep k (C := C)
  have hG := sum_lineTrace_piecesWord_seifertPieces (k := k) hJ (fun _ => 1)
    (fun l => l.rec (fun b => qdim k b.rep) fun c _ G b =>
      ∑ a, (1 : k) ^ c * hopfLinkScalar k b.rep a.rep * G a) (fun _ => rfl) (fun _ _ _ => rfl) [] g
  rw [show sphericalDim k C = ∑ a : SimpleClass C, qdim k a.rep ^ 2 by
    rw [sphericalDim]; exact Finset.sum_congr (by ext; simp) fun _ _ => rfl]
  refine Eq.trans ?_ (hG.trans (Finset.sum_congr rfl fun b _ => by simp))
  simp only [one_zpow, mul_one]
  rw [← hwl]
  refine BraidWord.kirbySum_eq_sum_lineTrace (by simp [seifertStrands]) _ (hw.symm ▸ hfix)
    fun col => ?_
  rw [hwl]
  exact top_piecesWord_seifertPieces [] g col

/-- **The number of the model without chains.** -/
theorem linkValue_nil {e : Fin (seifertStrands [] g) ≃ Fin L.numComponents}
    (hL : L.IsSeifertModel [] g e) {D : k} (hD : D ^ 2 = sphericalDim k C) :
    Modular.linkValue k C D L =
      ∑ b : SimpleClass C, (D / qdim k b.rep) ^ (2 * (g : ℤ) - 2) := by
  have := simple_unit k (C := C)
  have := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
  obtain ⟨d, hd⟩ := L.exists_isNumberedDiagram
  obtain ⟨hp, hn⟩ := hL.sigma_eq_zero
  have hD0 : D ≠ 0 := fun h0 => sphericalDim_ne_zero_of_isModularCategory (k := k) (C := C)
    (by rw [← hD, h0]; simp)
  have hm : L.numComponents = 2 * g + 1 := by
    rw [← Fin.equiv_iff_eq.1 ⟨e⟩]
    simp [seifertStrands]
    omega
  rw [Modular.linkValue_eq D hd.isComponentLabelled hd.representsFramed, reshetikhinTuraevFormula,
    hp, hn, hL.colouringSum_eq hd.isComponentLabelled hd.representsFramed, hm, sub_self, zpow_zero,
    mul_one, ← hD, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hb : qdim k b.rep ≠ 0 := qdim_ne_zero (k := k) b.rep (id_nonzero _)
  rw [zpow_sub₀ (div_ne_zero hD0 hb), zpow_mul, zpow_natCast, zpow_ofNat]
  field_simp
  ring

end SpatialFramedLink.IsSeifertModel

end Canon

end
