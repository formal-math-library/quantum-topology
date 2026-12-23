/-
The crossing of the ends of a cup at the first place, on derived categories.
-/
import Canon.FoamCategories.Webster.Proofs.CapModules
import Canon.FoamCategories.Webster.Proofs.CupFirst.BesideProjective
import Canon.FoamCategories.Webster.Proofs.CupFirst.CrossingBeside
import Canon.FoamCategories.Webster.Proofs.CupFirst.PairBlockDegree
import Canon.FoamCategories.Webster.Proofs.CupFirst.PairBlockValue
import Canon.FoamCategories.Webster.Proofs.CupFirst.RestBlockValue
import Canon.Lemmas.FloerLinks.Webster.CrossedBox
import Canon.Lemmas.FloerLinks.Webster.Moves.AppendedComposite
import Canon.Lemmas.FloerLinks.Webster.Moves.ArcLabels
import Canon.Lemmas.FloerLinks.Webster.Proofs.BoxRigid
import Canon.Lemmas.FloerLinks.Webster.TruncatedValue

/-!
# The crossing of the ends of a cup at the first place

In a row whose first two labels are those of the ends of an arc the crossed box, with the other
strands beside it, gives the crossed cup: derived tensoring with the cup at the first place and
then with the crossing of its ends is derived tensoring with the reversed cup, shifted as the
crossed box is.

## Main definitions

* `FloerLinks.Webster.CupFirst.relabelHom`: a map between algebras of rows, read for equal
  labels and contents.

## Main statements

* `FloerLinks.Webster.CupFirst.exists_boxBeside_relabel`: a box with strands beside it, read
  for equal labels and contents.
* `FloerLinks.Webster.CupFirst.nonempty_cup_comp_crossing_iso`: the crossed cup.
-/

noncomputable section

universe u v

open CategoryTheory Limits MulOpposite
open RightGradedModuleCat RightGradedModuleCat.GradedBimodule

attribute [local instance] IsIdempotentElem.Corner.instModule
  IsIdempotentElem.Corner.instAlgebra

namespace FloerLinks.Webster.CupFirst

open FoamCat.Webster KLR KLR.CupCap QuantumGroup
open Canon.Stendhal (RedAlgebra)
open FloerLinks.Webster.Stendhal (boxLabels)
open FloerLinks.Webster.RedKLR
open scoped Classical

attribute [local instance high] instBEqOfDecidableEq
attribute [local instance] tensorLeftModule tensorRightModule

section Ends

variable {I : Type u} {l : ℕ} {i : Fin (l + 2 - 1)}

variable (L : Fin (l + 2) → I → ℕ)

/-- The left end after the crossing. -/
theorem crossed_left (hi : (i : ℕ) = 0) :
    (L ∘ ⇑(crossingPerm i)⁻¹) (0 : Fin (l + 1)).castSucc = L (0 : Fin (l + 1)).succ := by
  show L ((crossingPerm i)⁻¹ _) = _
  rw [crossingPerm_eq_swap hi, Equiv.swap_inv]
  exact congrArg L (Equiv.swap_apply_left 0 1)

/-- The right end after the crossing. -/
theorem crossed_right (hi : (i : ℕ) = 0) :
    (L ∘ ⇑(crossingPerm i)⁻¹) (0 : Fin (l + 1)).succ = L (0 : Fin (l + 1)).castSucc := by
  show L ((crossingPerm i)⁻¹ _) = _
  rw [crossingPerm_eq_swap hi, Equiv.swap_inv]
  exact congrArg L (Equiv.swap_apply_right 0 1)

/-- The labels of the crossed box. -/
theorem capPair_crossed (hi : (i : ℕ) = 0) :
    capPair (L ∘ ⇑(crossingPerm i)⁻¹) (0 : Fin (l + 1)) =
      capPair L (0 : Fin (l + 1)) ∘ ⇑(crossingPerm (0 : Fin (2 - 1)))⁻¹ := by
  rw [crossingPerm_eq_swap (l := 0) rfl,
    show (Equiv.swap (0 : Fin 2) 1)⁻¹ = Equiv.swap 0 1 from Equiv.swap_inv _ _]
  funext x
  revert x
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · rw [Function.comp_apply, Equiv.swap_apply_left]
    exact crossed_left L hi
  · rw [Function.comp_apply, Equiv.swap_apply_right]
    exact crossed_right L hi

end Ends

section Relabel

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)]

/-- Relabelling along a heterogeneous equality of labels. -/
theorem heq_relabelEquiv {n : ℕ} {ls ls' : Fin n → I → ℕ} {ν : Multiset I} (h : ls = ls')
    (x : TensorProductAlgebra Q ls ν) : HEq (relabelEquiv Q h (rfl : ν = ν) x) x := by
  subst h
  rfl

omit [Fact (IsParameterPolynomials C Q)] in
/-- The value in an order of a relabelled element. -/
theorem val_algebraValue_relabelEquiv (hQ : IsParameterPolynomials C Q) {n : ℕ}
    (lam : Fin n → I → ℕ) {ls ls' : Fin n → I → ℕ} {ν ν' : Multiset I} (hls : ls = ls')
    (hν : ν = ν') {μ : I →₀ ℕ} (hμ : Finsupp.toMultiset μ = ν)
    (hμ' : Finsupp.toMultiset μ = ν') (π : Equiv.Perm (Fin n)) (h : ls = lam ∘ ⇑π⁻¹)
    (h' : ls' = lam ∘ ⇑π⁻¹) (x : TensorProductAlgebra Q ls ν) :
    (RedStrip.algebraValue hQ lam hμ' π h' (relabelEquiv Q hls hν x)).val =
      (RedStrip.algebraValue hQ lam hμ π h x).val := by
  subst hls hν
  rfl

/-- A map between algebras of rows, read for equal labels and contents. -/
def relabelHom {l₁ l₂ : ℕ} {pair pair₁ : Fin l₁ → I → ℕ} {γ γ₁ : Multiset I}
    {ls' ms' : Fin l₂ → I → ℕ} {ν' ν₁' : Multiset I} (hp : pair = pair₁) (hγ : γ = γ₁)
    (hs' : ls' = ms') (hν' : ν' = ν₁')
    (ι : TensorProductAlgebra Q pair γ →ₙₐ[k] TensorProductAlgebra Q ls' ν') :
    TensorProductAlgebra Q pair₁ γ₁ →ₙₐ[k] TensorProductAlgebra Q ms' ν₁' := by
  subst hp hγ hs' hν'
  exact ι

/-- Its value on a relabelled element. -/
theorem relabelHom_apply {l₁ l₂ : ℕ} {pair pair₁ : Fin l₁ → I → ℕ} {γ γ₁ : Multiset I}
    {ls' ms' : Fin l₂ → I → ℕ} {ν' ν₁' : Multiset I} (hp : pair = pair₁) (hγ : γ = γ₁)
    (hs' : ls' = ms') (hν' : ν' = ν₁')
    (ι : TensorProductAlgebra Q pair γ →ₙₐ[k] TensorProductAlgebra Q ls' ν')
    (p : TensorProductAlgebra Q pair γ) :
    relabelHom hp hγ hs' hν' ι (relabelEquiv Q hp hγ p) = relabelEquiv Q hs' hν' (ι p) := by
  subst hp hγ hs' hν'
  rfl

/-- **A box with strands beside it, read for equal labels and contents.** -/
theorem exists_boxBeside_relabel {l₀ l₁ l₂ : ℕ} {ls ms : Fin l₀ → I → ℕ} {ν ν₁ : Multiset I}
    {pair pair₁ : Fin l₁ → I → ℕ} {γ γ₁ : Multiset I} {ls' ms' : Fin l₂ → I → ℕ}
    {ν' ν₁' : Multiset I} (hs : ls = ms) (hν : ν = ν₁) (hp : pair = pair₁) (hγ : γ = γ₁)
    (hs' : ls' = ms') (hν' : ν' = ν₁')
    {ι : TensorProductAlgebra Q pair γ →ₙₐ[k] TensorProductAlgebra Q ls' ν'}
    {M : Mod C Q D pair γ}
    {X : GradedBimodule (grading C Q D ls ν) (grading C Q D ls' ν') ℤ}
    (hX : BoxBeside ι (asRightModule M) X)
    (hι : ∀ n, ∀ p ∈ grading C Q D pair γ n, ι p ∈ grading C Q D ls' ν' n)
    (hproj : Module.Projective (TensorProductAlgebra Q pair γ) (BesideStrip ι)) :
    ∃ (M₁ : Mod C Q D pair₁ γ₁)
      (hX₁ : BoxBeside (relabelHom hp hγ hs' hν' ι) (asRightModule M₁)
        (castBimodule hs hν hs' hν' X)),
      Nonempty ((castBlock C Q D hp hγ).obj
          ((scaledQuasiIso C Q D pair γ).Q.obj (moduleAt 0 M)) ≅
        (scaledQuasiIso C Q D pair₁ γ₁).Q.obj (moduleAt 0 M₁)) ∧
      (IsZero M₁ → IsZero M) ∧
      (∀ n, ∀ p ∈ grading C Q D pair₁ γ₁ n,
        relabelHom hp hγ hs' hν' ι p ∈ grading C Q D ms' ν₁' n) ∧
      Module.Projective (TensorProductAlgebra Q pair₁ γ₁)
        (BesideStrip (relabelHom hp hγ hs' hν' ι)) ∧
      ∀ x c, (∀ p, c * ι p = ι p * c) → (∀ m, x • hX.pr m = op c • hX.pr m) →
        (∀ p, relabelEquiv Q hs' hν' c * relabelHom hp hγ hs' hν' ι p =
            relabelHom hp hγ hs' hν' ι p * relabelEquiv Q hs' hν' c) ∧
        ∀ m, relabelEquiv Q hs hν x • hX₁.pr m =
          op (relabelEquiv Q hs' hν' c) • hX₁.pr m := by
  subst hs hν hp hγ hs' hν'
  exact ⟨M, hX, ⟨Iso.refl _⟩, id, hι, hproj, fun x c h h' => ⟨h, h'⟩⟩

end Relabel

/-- The two right actions on a balanced tensor product with a bimodule agree. -/
theorem rightAct_eq_smul {A B : Type u} [Ring A] [Ring B] {M X : Type u} [AddCommGroup M]
    [Module Aᵐᵒᵖ M] [AddCommGroup X] [Module A X] [Module Bᵐᵒᵖ X] [SMulCommClass A Bᵐᵒᵖ X]
    (b : Bᵐᵒᵖ) (z : BalancedTensorProduct A M X) : rightAct b z = b • z := by
  induction z using tmulHom_induction with
  | zero => rw [map_zero, smul_zero]
  | tmul m x => rfl
  | add y y' hy hy' => rw [map_add, smul_add, hy, hy']

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)] {D : ℕ} [NeZero D]
  {w : List I}

/-- The crossed box for labels known to be those of an arc. -/
theorem nonempty_crossing_box_iso {α β α' β' : I → ℕ} {a t : ℤ}
    (hbox : IsCrossedBox C Q D w α a t) (hβ : β = dualWeight C w α) (hα' : α' = β)
    (hβ' : β' = α) (h : ![α', β'] = ![α, β] ∘ ⇑(crossingPerm (0 : Fin (2 - 1)))⁻¹)
    (hg : content C w α' = content C w α) {K} (hK : IsDerivedTensor
      (crossingBimodule C D Q ![α, β] (0 : Fin (2 - 1)) (content C w α)) K)
    {M₁ : Mod C Q D (![α, β] ∘ ⇑(crossingPerm (0 : Fin (2 - 1)))⁻¹) (content C w α)}
    (i₁ : (castBlock C Q D h hg).obj ((scaledQuasiIso C Q D _ _).Q.obj
        (moduleAt 0 (boxModule C Q D w α' β'))) ≅
      (scaledQuasiIso C Q D _ _).Q.obj (moduleAt 0 M₁)) :
    Nonempty (K.obj ((scaledQuasiIso C Q D _ _).Q.obj (moduleAt 0 (boxModule C Q D w α β))) ≅
      (shift C Q D _ _ a t).obj ((scaledQuasiIso C Q D _ _).Q.obj (moduleAt 0 M₁))) := by
  subst hβ hα' hβ'
  obtain ⟨e⟩ := hbox h hg K hK
  exact ⟨e ≪≫ (shiftCastIso h hg a t).app _ ≪≫ (shift C Q D _ _ a t).mapIso i₁⟩

variable {l : ℕ} (hQ : IsParameterPolynomials C Q) (L : Fin (l + 2) → I → ℕ) {μ g : I →₀ ℕ}
  {ν : Multiset I} {i : Fin (l + 2 - 1)} (hi : (i : ℕ) = 0)

include hi in
/-- **Diagrams beside the box pass through the crossing inside it.** -/
theorem restBelow_smul_crossingBeside (hν : Finsupp.toMultiset μ = ν)
    (hg : Finsupp.toMultiset g = capContent C w L (0 : Fin (l + 1)))
    (hg' : Finsupp.toMultiset g =
      capContent C w (L ∘ ⇑(crossingPerm i)⁻¹) (0 : Fin (l + 1)))
    (hμg : Finsupp.toMultiset (μ + g) = ν + capContent C w L (0 : Fin (l + 1)))
    (hμg' : Finsupp.toMultiset (μ + g) =
      ν + capContent C w (L ∘ ⇑(crossingPerm i)⁻¹) (0 : Fin (l + 1)))
    (hN : ν + capContent C w (L ∘ ⇑(crossingPerm i)⁻¹) (0 : Fin (l + 1)) =
      ν + capContent C w L (0 : Fin (l + 1)))
    (κ : (crossingBimodule C D Q (capPair L (0 : Fin (l + 1))) (0 : Fin (2 - 1))
        (capContent C w L (0 : Fin (l + 1)))).carrier →+
      (crossingBimodule C D Q L i (ν + capContent C w L (0 : Fin (l + 1)))).carrier)
    (hκ : ∀ b, RedStrip.braidingValue hQ L hμg 1 (crossingPerm i) rfl (κ b) =
      pairBlock hQ.toOther L μ g (RedStrip.braidingValue hQ (boxLabels L (0 : Fin (l + 1))) hg 1
        (crossingPerm (0 : Fin (2 - 1))) rfl b))
    (r : RedAlgebra hQ.toOther (L ∘ gapSkip (0 : Fin (l + 1))) μ)
    (r' : RedAlgebra hQ.toOther ((L ∘ ⇑(crossingPerm i)⁻¹) ∘ gapSkip (0 : Fin (l + 1))) μ)
    (hr : HEq r r')
    (b : (crossingBimodule C D Q (capPair L (0 : Fin (l + 1))) (0 : Fin (2 - 1))
      (capContent C w L (0 : Fin (l + 1)))).carrier) :
    restBelow C Q w L hν hg hQ r • κ b =
      op (relabelEquiv Q rfl hN
          (restBelow C Q w (L ∘ ⇑(crossingPerm i)⁻¹) hν hg' hQ r')) • κ b := by
  refine (RedStrip.braidingStrip_bijective_crossing hQ L hμg i rfl).injective (Strip.ext ?_)
  show RedStrip.braidingValue hQ L hμg 1 (crossingPerm i) rfl _ =
    RedStrip.braidingValue hQ L hμg 1 (crossingPerm i) rfl _
  refine (RedStrip.braidingValue_smul hQ L hμg 1 (crossingPerm i) rfl _ (κ b)).trans (Eq.trans ?_
    (RedStrip.braidingValue_op_smul hQ L hμg 1 (crossingPerm i) rfl (mul_one _).symm rfl
      _ (κ b)).symm)
  rw [hκ]
  refine Eq.trans ?_ (congrArg (_ * ·)
    (val_algebraValue_relabelEquiv hQ L rfl hN hμg' hμg (crossingPerm i) rfl rfl _).symm)
  exact algebraValue_restBelow_mul_pairBlock hQ L (crossingPerm_castLE hi)
    (crossingPerm_of_two_le hi) rfl hν hg hg' hμg hμg' r r' hr _
    (RedStrip.braidingStrip hQ (boxLabels L (0 : Fin (l + 1))) hg 1
      (crossingPerm (0 : Fin (2 - 1))) rfl (mul_one _).symm b).left_val
    (RedStrip.braidingStrip hQ (boxLabels L (0 : Fin (l + 1))) hg 1
      (crossingPerm (0 : Fin (2 - 1))) rfl (mul_one _).symm b).val_right

/-- **The crossed cup at the first place.** -/
theorem nonempty_cup_comp_crossing_iso {l : ℕ} (hw : C.IsLongestWord w)
    (hres : ∀ {m : ℕ} (ls : Fin m → I → ℕ) (ν : Multiset I), HasUpperResolutions C Q D ls ν)
    (L : Fin (l + 2) → I → ℕ) {i : Fin (l + 2 - 1)} (hi : (i : ℕ) = 0) (ν : Multiset I)
    (hd : L (0 : Fin (l + 1)).succ = dualWeight C w (L (0 : Fin (l + 1)).castSucc)) {a t : ℤ}
    (hbox : IsCrossedBox C Q D w (L (0 : Fin (l + 1)).castSucc) a t)
    (e : L ∘ gapSkip (0 : Fin (l + 1)) = (L ∘ ⇑(crossingPerm i)⁻¹) ∘ gapSkip (0 : Fin (l + 1)))
    (hG : capContent C w (L ∘ ⇑(crossingPerm i)⁻¹) (0 : Fin (l + 1)) =
      capContent C w L (0 : Fin (l + 1))) {K₁ K₂ K₃}
    (hK₁ : IsDerivedTensor (cupBimodule C Q D w L (0 : Fin (l + 1)) ν) K₁)
    (hK₂ : IsDerivedTensor (crossingBimodule C D Q L i
      (ν + capContent C w L (0 : Fin (l + 1)))) K₂)
    (hK₃ : IsDerivedTensor
      (cupBimodule C Q D w (L ∘ ⇑(crossingPerm i)⁻¹) (0 : Fin (l + 1)) ν) K₃) :
    Nonempty (K₁ ⋙ K₂ ≅ castBlock C Q D e rfl ⋙ K₃ ⋙
      castBlock C Q D rfl (congrArg (ν + ·) hG) ⋙ shift C Q D _ _ a t) := by
  obtain rfl : (‹DecidableEq I› : DecidableEq I) = fun a b => Classical.propDecidable (a = b) :=
    Subsingleton.elim _ _
  have hQ : IsParameterPolynomials C Q := Fact.out
  let μ := Multiset.toFinsupp ν
  let g := Multiset.toFinsupp (capContent C w L (0 : Fin (l + 1)))
  have hν : Finsupp.toMultiset μ = ν := Multiset.toFinsupp_toMultiset ν
  have hg : Finsupp.toMultiset g = capContent C w L (0 : Fin (l + 1)) :=
    Multiset.toFinsupp_toMultiset _
  have hg' : Finsupp.toMultiset g =
      capContent C w (L ∘ ⇑(crossingPerm i)⁻¹) (0 : Fin (l + 1)) := hg.trans hG.symm
  have hμg : Finsupp.toMultiset (μ + g) = ν + capContent C w L (0 : Fin (l + 1)) := by
    rw [map_add, hν, hg]
  have hμg' : Finsupp.toMultiset (μ + g) =
      ν + capContent C w (L ∘ ⇑(crossingPerm i)⁻¹) (0 : Fin (l + 1)) := by
    rw [map_add, hν, hg']
  -- the two ends
  have hd' : (L ∘ ⇑(crossingPerm i)⁻¹) (0 : Fin (l + 1)).succ =
      dualWeight C w ((L ∘ ⇑(crossingPerm i)⁻¹) (0 : Fin (l + 1)).castSucc) :=
    (crossed_right L hi).trans ((dualWeight_involutive hw _).symm.trans
      (congrArg (dualWeight C w) (hd.symm.trans (crossed_left L hi).symm)))
  have hP : capPair (L ∘ ⇑(crossingPerm i)⁻¹) (0 : Fin (l + 1)) =
      capPair L (0 : Fin (l + 1)) ∘ ⇑(crossingPerm (0 : Fin (2 - 1)))⁻¹ := capPair_crossed L hi
  -- the two boxes with strands beside them
  have hmod := hasCapModules_of_isLongestWord C Q D w L (0 : Fin (l + 1)) hw hd ν
  have hmod' := hasCapModules_of_isLongestWord C Q D w (L ∘ ⇑(crossingPerm i)⁻¹)
    (0 : Fin (l + 1)) hw hd' ν
  have hN : ν + capContent C w (L ∘ ⇑(crossingPerm i)⁻¹) (0 : Fin (l + 1)) =
      ν + capContent C w L (0 : Fin (l + 1)) := congrArg (ν + ·) hG
  let ι' := relabelHom (Q := Q) hP hG rfl hN (boxBelow C Q w (L ∘ ⇑(crossingPerm i)⁻¹) ν)
  let hX : BoxBeside (boxBelow C Q w L ν)
      (asRightModule (boxModule C Q D w (L (0 : Fin (l + 1)).castSucc) (L (0 : Fin (l + 1)).succ)))
      (cupBimodule C Q D w L (0 : Fin (l + 1)) ν) := boxBeside C Q D w L ν hmod
  let hX₀ : BoxBeside (boxBelow C Q w (L ∘ ⇑(crossingPerm i)⁻¹) ν)
      (asRightModule (boxModule C Q D w
        ((L ∘ ⇑(crossingPerm i)⁻¹) (0 : Fin (l + 1)).castSucc)
        ((L ∘ ⇑(crossingPerm i)⁻¹) (0 : Fin (l + 1)).succ)))
      (cupBimodule C Q D w (L ∘ ⇑(crossingPerm i)⁻¹) (0 : Fin (l + 1)) ν) :=
    boxBeside C Q D w (L ∘ ⇑(crossingPerm i)⁻¹) ν hmod'
  obtain ⟨M', hX', ⟨i₁⟩, hM', hι'm, hproj', hrest'⟩ := exists_boxBeside_relabel (D := D)
    e.symm rfl hP hG rfl hN hX₀
    (fun n p hp => boxBelow_mem_grading (L ∘ ⇑(crossingPerm i)⁻¹) ν n p hp)
    (projective_besideStrip_boxBelow C Q w (L ∘ ⇑(crossingPerm i)⁻¹) ν)
  -- the crossing inside the box
  have hπ := crossingPerm_castLE hi
  have hrest := crossingPerm_of_two_le hi
  have htop : ∀ p, (RedStrip.algebraValue hQ L hμg 1 rfl (boxBelow C Q w L ν p)).val =
      pairBlock hQ.toOther L μ g
        (RedStrip.algebraValue hQ (boxLabels L (0 : Fin (l + 1))) hg 1 rfl p).val := fun p =>
    algebraValue_boxBelow hQ L (π := 1) (π₂ := 1) (fun _ => rfl) (fun _ _ => rfl) rfl rfl hν hg
      hμg p
  have hbot : ∀ p, (RedStrip.algebraValue hQ L hμg (crossingPerm i) rfl (ι' p)).val =
      pairBlock hQ.toOther L μ g (RedStrip.algebraValue hQ (boxLabels L (0 : Fin (l + 1))) hg
        (crossingPerm (0 : Fin (2 - 1))) rfl p).val := fun p => by
    obtain ⟨p, rfl⟩ := (relabelEquiv Q hP hG).surjective p
    rw [relabelHom_apply, val_algebraValue_relabelEquiv hQ L rfl hN hμg' hμg _ rfl,
      algebraValue_boxBelow hQ L hπ hrest rfl hP hν hg' hμg' p,
      val_algebraValue_relabelEquiv hQ (boxLabels L (0 : Fin (l + 1))) hP hG hg' hg _ hP rfl]
  have hdeg : ∀ (z : ℤ), ∀ b ∈ (crossingBimodule C D Q (capPair L (0 : Fin (l + 1)))
      (0 : Fin (2 - 1)) (capContent C w L (0 : Fin (l + 1)))).deg z,
      ∃ y ∈ (crossingBimodule C D Q L i (ν + capContent C w L (0 : Fin (l + 1)))).deg z,
        RedStrip.braidingValue hQ L hμg 1 (crossingPerm i) rfl y =
          pairBlock hQ.toOther L μ g (RedStrip.braidingValue hQ (boxLabels L (0 : Fin (l + 1)))
            hg 1 (crossingPerm (0 : Fin (2 - 1))) rfl b) := fun z b hb =>
    exists_mem_deg_braidingValue_eq_pairBlock hQ L μ g hg hμg hi rfl rfl z hb
  obtain ⟨hY, hκ⟩ : ∃ hY : CrossBeside (boxBelow C Q w L ν) ι'
      (crossingBimodule C D Q (capPair L (0 : Fin (l + 1))) (0 : Fin (2 - 1))
        (capContent C w L (0 : Fin (l + 1))))
      (crossingBimodule C D Q L i (ν + capContent C w L (0 : Fin (l + 1)))),
      ∀ b, RedStrip.braidingValue hQ L hμg 1 (crossingPerm i) rfl (hY.κ b) =
        pairBlock hQ.toOther L μ g (RedStrip.braidingValue hQ (boxLabels L (0 : Fin (l + 1))) hg 1
          (crossingPerm (0 : Fin (2 - 1))) rfl b) :=
    ⟨crossingBeside hQ L hg hμg hi htop hbot hdeg,
      braidingValue_crossingBeside hQ L hg hμg hi htop hbot hdeg⟩
  -- the diagrams beside the boxes pass through the crossing
  have hpair : ∀ x, ∃ c c', IsRestPair hX hX' hY x c c' := fun x => by
    obtain ⟨r, rfl⟩ := topValue_surjective hν hQ x
    obtain ⟨r', hr⟩ : ∃ r' : RedAlgebra hQ.toOther
        ((L ∘ ⇑(crossingPerm i)⁻¹) ∘ gapSkip (0 : Fin (l + 1))) μ, HEq r r' :=
      ⟨cast (congrArg (fun ls => RedAlgebra hQ.toOther ls μ) e) r, (cast_heq _ _).symm⟩
    have hx : relabelEquiv Q e.symm (rfl : ν = ν)
        (topValue Q (L ∘ ⇑(crossingPerm i)⁻¹) hν hQ r') = topValue Q L hν hQ r :=
      eq_of_heq ((heq_relabelEquiv e.symm _).trans (heq_topValue hQ e hν r r' hr).symm)
    obtain ⟨hc, hc'⟩ := hrest' (topValue Q (L ∘ ⇑(crossingPerm i)⁻¹) hν hQ r')
      (restBelow C Q w (L ∘ ⇑(crossingPerm i)⁻¹) hν hg' hQ r')
      (restBelow_mul_boxBelow hν hg' hQ r') (topValue_smul_boxBeside_pr hν hg' hQ hmod' r')
    rw [hx] at hc'
    exact ⟨restBelow C Q w L hν hg hQ r,
      relabelEquiv Q rfl hN (restBelow C Q w (L ∘ ⇑(crossingPerm i)⁻¹) hν hg' hQ r'),
      restBelow_mul_boxBelow hν hg hQ r, hc, topValue_smul_boxBeside_pr hν hg hQ hmod r, hc',
      restBelow_smul_crossingBeside hQ L hi hν hg hg' hμg hμg' hN hY.κ hκ r r' hr⟩
  -- the crossed box
  have := finite_carrier_crossingBimodule Q C D (capPair L (0 : Fin (l + 1)))
    (0 : Fin (2 - 1)) (capContent C w L (0 : Fin (l + 1)))
  obtain ⟨K₀, hK₀⟩ := exists_isDerivedTensor C Q D
    (hres (capPair L (0 : Fin (l + 1))) (capContent C w L (0 : Fin (l + 1))))
    (crossingBimodule C D Q (capPair L (0 : Fin (l + 1))) (0 : Fin (2 - 1))
      (capContent C w L (0 : Fin (l + 1))))
  obtain ⟨val⟩ := nonempty_crossing_box_iso hbox hd (crossed_left L hi) (crossed_right L hi)
    hP hG hK₀ i₁
  have hne : ¬ IsZero M' := fun h =>
    (boxModule_rigid (CartanDatum.IsLongestWord.isFiniteType C hw) hw _ _ hd').2.1 (hM' h)
  obtain ⟨n, rfl, R, -, hTor, hex, f, hf, hfr, hfact, hfdeg⟩ :=
    exists_truncated_of_value (crossingBimodule C D Q (capPair L (0 : Fin (l + 1)))
      (0 : Fin (2 - 1)) (capContent C w L (0 : Fin (l + 1)))) hK₀ (hres _ _) hne val
  obtain ⟨K₃', hK₃', ⟨i₃⟩⟩ := isDerivedTensor_castBimodule e.symm rfl rfl hN hK₃
  have := projective_besideStrip_boxBelow C Q w L ν
  have := hproj'
  obtain ⟨i₀⟩ := BoxBeside.nonempty_derivedTensor_comp_shift_iso hX hX' hY
    (fun n p hp => boxBelow_mem_grading L ν n p hp) hι'm hpair R hTor hex a
    ⟨⟨f, map_add f⟩, fun b z => (hfact b z).trans (rightAct_eq_smul b (f z))⟩ hf hfr hfdeg
    (hres _ _) (hres _ _) hK₁ hK₂ hK₃'
  exact ⟨i₀ ≪≫ Functor.isoWhiskerRight
    ((Functor.leftUnitor K₃').symm ≪≫ Functor.isoWhiskerRight
      ((castBlockReflIso (e.trans e.symm) rfl).symm ≪≫ (castBlockComp e rfl e.symm rfl).symm) K₃'
      ≪≫ Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ i₃) _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (Functor.associator _ _ _)⟩

end FloerLinks.Webster.CupFirst

end
