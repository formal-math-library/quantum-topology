/-
A crossing exchanges with a cup at the first place that it avoids.
-/
import Canon.FoamCategories.Webster.Proofs.CupFirst.InducedBridge
import Canon.FoamCategories.Webster.Proofs.CupFirst.FrameOrders
import Canon.FoamCategories.Webster.Proofs.CupFirst.RestCrossing
import Canon.FoamCategories.Webster.Proofs.CupFirst.CrossingValue
import Canon.FoamCategories.Webster.Proofs.CupCapClasses.BaseValue
import Canon.FoamCategories.Webster.Proofs.OrderStrips.FrameProducts
import Canon.FoamCategories.Webster.Proofs.OrderStrips.FirstBlockExchange
import Canon.FoamCategories.Webster.Proofs.RedStrip.CrossingGenerators
import Canon.Lemmas.FloerLinks.Webster.Moves.GeneratorIso
import Canon.Lemmas.FloerLinks.Webster.Moves.ExchangeBimodules

/-!
# A crossing and a cup at the first place exchange

A cup at the first place is induced from the box and the other strands, and a crossing that avoids
its ends is a strip between two orders of all strands as well as one between two orders of the
other strands. So the crossing passes the cup: the two products of bimodules are isomorphic and
neither has higher `Tor` between its factors (Webster, proof of Theorem 8.6).

## Main statements

* `FloerLinks.Webster.CupFirst.productsAgree_crossing_cup_zero`: the products agree.
* `FloerLinks.Webster.CupFirst.productsAgree_crossing_cup_front`: they agree for a weight and
  its dual along a reduced word of the longest element.
-/

noncomputable section

universe u v

open MulOpposite BalancedTensorProduct
open scoped TensorProduct Classical

namespace FloerLinks.Webster.CupFirst

open FoamCat.Webster KLR KLR.CupCap QuantumGroup
open Canon.Stendhal (finP)
open FloerLinks.Webster.RedKLR
open FloerLinks.Webster.RedCut (redColours orderList)
open KLRAlgebra (lo hi)

attribute [local instance high] instBEqOfDecidableEq
attribute [local instance] IsIdempotentElem.Corner.instModule IsIdempotentElem.Corner.instAlgebra
  tensorLeftModule tensorRightModule

/-- The corners of equal idempotents. -/
def cornerCast {R : Type u} [Ring R] {a b : R} (h : a = b) {ha : IsIdempotentElem a}
    {hb : IsIdempotentElem b} : ha.Corner ≃+* hb.Corner := by
  subst h
  exact RingEquiv.refl _

/-- It keeps the element of the ring. -/
theorem cornerVal_cornerCast {R : Type u} [Ring R] {a b : R} (h : a = b)
    {ha : IsIdempotentElem a} {hb : IsIdempotentElem b} (x : ha.Corner) :
    cornerVal (cornerCast h (hb := hb) x) = cornerVal x := by
  subst h
  rfl

section Cast

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ}
  {l l' : ℕ} {a b : Fin l → I → ℕ} {c : Fin l' → I → ℕ} {α β β' : Multiset I}

/-- A bimodule read for an equal row above and an equal block below, with its actions and its
degrees. -/
theorem exists_castBimodule_addEquiv (e : a = b) (eν : β = β')
    (P : RightGradedModuleCat.GradedBimodule (grading C Q D a α) (grading C Q D c β) ℤ) :
    ∃ φ : (castBimodule e rfl rfl eν P).carrier ≃+ P.carrier,
      (∀ (t : TensorProductAlgebra Q b α) x,
        φ (t • x) = relabelEquiv Q e.symm rfl t • φ x) ∧
      (∀ (t : TensorProductAlgebra Q c β') x,
        φ (op t • x) = op (relabelEquiv Q rfl eν.symm t) • φ x) ∧
      ∀ (z : ℤ) x, x ∈ (castBimodule e rfl rfl eν P).deg z ↔ φ x ∈ P.deg z := by
  subst e eν
  exact ⟨AddEquiv.refl _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => Iff.rfl⟩

/-- A projective right factor, read for an equal row and block, still has no higher `Tor`. -/
theorem isTorAcyclic_castBimodule_of_projective {l₀ : ℕ} {a₀ : Fin l₀ → I → ℕ} {α₀ : Multiset I}
    (G : RightGradedModuleCat.GradedBimodule (grading C Q D a₀ α₀) (grading C Q D b α) ℤ)
    (e : a = b) (eν : β = β')
    (P : RightGradedModuleCat.GradedBimodule (grading C Q D a α) (grading C Q D c β) ℤ)
    (hP : Module.Projective (TensorProductAlgebra Q a α) P.carrier) :
    IsTorAcyclic (TensorProductAlgebra Q b α) G.carrier
      (castBimodule e rfl rfl eν P).carrier := by
  subst e eν
  have : Module.Projective (TensorProductAlgebra Q a α)
      (castBimodule rfl rfl rfl rfl P).carrier := hP
  exact isTorAcyclic_of_projective_right

/-- The values of an element of equal blocks. -/
theorem algebraValue_relabelEquiv [Fintype I] (hQ : IsParameterPolynomials C Q)
    (lam : Fin l → I → ℕ) (π : Equiv.Perm (Fin l)) {ρ ρ' : Multiset I} (eρ : ρ = ρ') {m : I →₀ ℕ}
    (hm : Finsupp.toMultiset m = ρ') (hm' : Finsupp.toMultiset m = ρ)
    (t : TensorProductAlgebra Q (lam ∘ ⇑π⁻¹) ρ) :
    RedStrip.algebraValue hQ lam hm π rfl (relabelEquiv Q rfl eρ t) =
      RedStrip.algebraValue hQ lam hm' π rfl t := by
  subst eρ
  rfl

/-- Relabelling there and back. -/
theorem relabelEquiv_symm_apply (eν : β = β') (t : TensorProductAlgebra Q c β) :
    relabelEquiv Q rfl eν.symm (relabelEquiv Q (rfl : c = c) eν t) = t := by
  subst eν
  rfl

/-- A relabelled element carried back. -/
theorem cast_relabelEquiv (e : a = b) (t : TensorProductAlgebra Q b α) :
    e ▸ relabelEquiv Q e.symm (rfl : α = α) t = t := by
  subst e
  rfl

end Cast

variable {I : Type u} [Fintype I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)] {D : ℕ} [NeZero D]
  {w₀ : List I} {l : ℕ}

set_option maxHeartbeats 1600000 in
-- the types of the strips and modules are long
/-- **A crossing that avoids the ends of a cup at the first place passes it.** -/
theorem productsAgree_crossing_cup_zero (hQ : IsParameterPolynomials C Q)
    (Lam : Fin (l + 2) → I → ℕ) {ν : Multiset I} {μ g : I →₀ ℕ}
    (hν : Finsupp.toMultiset μ = ν)
    (hg : Finsupp.toMultiset g = capContent C w₀ Lam (0 : Fin (l + 1)))
    (i : Fin (l + 2 - 1)) (i' : Fin (l - 1)) (hi : (i' : ℕ) + 2 = i)
    (hcap : HasCapModules C Q D w₀ Lam (0 : Fin (l + 1)) ν)
    (hcap' : HasCapModules C Q D w₀ (Lam ∘ ⇑(crossingPerm i)⁻¹) (0 : Fin (l + 1)) ν)
    (e : (Lam ∘ ⇑(crossingPerm i)⁻¹) ∘ gapSkip (0 : Fin (l + 1)) =
      (Lam ∘ gapSkip (0 : Fin (l + 1))) ∘ ⇑(crossingPerm i')⁻¹)
    (eν : ν + capContent C w₀ (Lam ∘ ⇑(crossingPerm i)⁻¹) (0 : Fin (l + 1)) =
      ν + capContent C w₀ Lam (0 : Fin (l + 1))) :
    ProductsAgree (cupBimodule C Q D w₀ Lam 0 ν)
      (crossingBimodule C D Q Lam i (ν + capContent C w₀ Lam 0))
      (crossingBimodule C D Q (Lam ∘ gapSkip (0 : Fin (l + 1))) i' ν)
      (castBimodule e rfl rfl eν
        (cupBimodule C Q D w₀ (Lam ∘ ⇑(crossingPerm i)⁻¹) 0 ν)) := by
  -- the two orders
  have h₀ := crossingPerm_apply_zero (l := l) (i := i) (by omega)
  have h₁ := crossingPerm_apply_one (l := l) (i := i) (by omega)
  have hν₂ : Finsupp.toMultiset (μ + g) = ν + capContent C w₀ Lam (0 : Fin (l + 1)) := by
    rw [map_add, hν, hg]
  let π := RedStrip.toBlock hQ.toOther Lam (size_wholeWeight (l := l) μ g)
  let π₁ := restCut hQ.toOther Lam μ
  have hunit : ∀ (w : Equiv.Perm (Fin (l + 2))), w 0 = 0 → w 1 = 1 →
      π (wholeIdem hQ Lam μ g w) = RedStrip.blockUnit hQ.toOther Lam (μ + g) w := fun w a b => by
    show π (orderIdem _ _ _ (endsOrder I l ++ orderList (restEmb w))) = _
    rw [← orderList_inv a b]
    exact RedStrip.toBlock_orderIdem _ w
  have hu1 := hunit 1 rfl rfl
  have huτ := hunit (crossingPerm i) h₀ h₁
  let he := isIdempotentElem_wholeIdem hQ Lam μ g 1
  let hge := isIdempotentElem_wholeIdem hQ Lam μ g (crossingPerm i)
  let he₁ := isIdempotentElem_restOrderIdem hQ Lam (μ := μ) (w := (1 : Equiv.Perm (Fin (l + 2))))
  let hg₁ := isIdempotentElem_restOrderIdem hQ Lam (μ := μ) (w := crossingPerm i)
  let α : TensorProductAlgebra Q Lam (ν + capContent C w₀ Lam (0 : Fin (l + 1))) ≃+*
      (he.map π).Corner :=
    (RedStrip.algebraValue hQ Lam hν₂ 1 rfl).trans (cornerCast hu1.symm)
  let ατ : TensorProductAlgebra Q (Lam ∘ ⇑(crossingPerm i)⁻¹)
      (ν + capContent C w₀ Lam (0 : Fin (l + 1))) ≃+* (hge.map π).Corner :=
    (RedStrip.algebraValue hQ Lam hν₂ (crossingPerm i) rfl).trans (cornerCast huτ.symm)
  let α₁ : TensorProductAlgebra Q (Lam ∘ gapSkip (0 : Fin (l + 1))) ν ≃+* (he₁.map π₁).Corner :=
    restCornerEquiv hQ Lam hν (w := 1) rfl rfl
  let α₁τ : TensorProductAlgebra Q ((Lam ∘ gapSkip (0 : Fin (l + 1))) ∘ ⇑(crossingPerm i')⁻¹) ν ≃+*
      (hg₁.map π₁).Corner :=
    (relabelEquiv Q e.symm rfl).toRingEquiv.trans (restCornerEquiv hQ Lam hν h₀ h₁)
  -- the crossing as a strip of all strands and as one of the other strands
  let Φ := AddEquiv.ofBijective
    (RedStrip.braidingStrip hQ Lam hν₂ 1 (crossingPerm i) rfl (mul_one _).symm)
    (RedStrip.braidingStrip_bijective_crossing hQ Lam hν₂ i rfl)
  let βB : BraidingBimodule Q Lam (crossingPerm i) (ν + capContent C w₀ Lam (0 : Fin (l + 1))) ≃+
      Strip (NonUnitalRingHom.id (RedStrip.CutBlock hQ.toOther Lam (μ + g))) (he.map π)
        (NonUnitalRingHom.id (RedStrip.CutBlock hQ.toOther Lam (μ + g))) (hge.map π) :=
    (Φ.trans
      (Strip.congrLeft (i' := NonUnitalRingHom.id _) (he' := he.map π) hu1.symm).toAddEquiv).trans
      (Strip.congrRight (j' := NonUnitalRingHom.id _) (hf' := hge.map π) huτ.symm).toAddEquiv
  have hval : ∀ x, (βB x).val =
      RedStrip.braidingValue hQ Lam hν₂ 1 (crossingPerm i) rfl x := fun x => rfl
  have hBl : ∀ t x, βB (t • x) = α t • βB x := fun t x => Strip.ext
    ((RedStrip.braidingValue_smul hQ Lam hν₂ 1 (crossingPerm i) rfl t x).trans
      (congrArg (· * RedStrip.braidingValue hQ Lam hν₂ 1 (crossingPerm i) rfl x)
        (cornerVal_cornerCast hu1.symm _).symm))
  have hBr : ∀ b x, βB (op b • x) = op (ατ b) • βB x := fun b x => Strip.ext
    ((RedStrip.braidingValue_op_smul hQ Lam hν₂ 1 (crossingPerm i) rfl (mul_one _).symm rfl b
      x).trans
      (congrArg (RedStrip.braidingValue hQ Lam hν₂ 1 (crossingPerm i) rfl x * ·)
        (cornerVal_cornerCast huτ.symm _).symm))
  obtain ⟨β, hβl, hβr, hβval⟩ := exists_restStrip hQ Lam hν hi h₀ h₁
  let βW : BraidingBimodule Q (Lam ∘ gapSkip (0 : Fin (l + 1))) (crossingPerm i') ν ≃+
      Strip (NonUnitalRingHom.id _) (he₁.map π₁) (NonUnitalRingHom.id _) (hg₁.map π₁) := β
  have hWr : ∀ b x, βW (op b • x) = op (α₁τ b) • βW x := fun b x => by
    refine Eq.trans ?_ (hβr (relabelEquiv Q e.symm rfl b) x)
    exact congrArg (fun s : TensorProductAlgebra Q (((Lam ∘ ⇑(1 : Equiv.Perm (Fin (l + 2)))⁻¹) ∘
      gapSkip (0 : Fin (l + 1))) ∘ ⇑(crossingPerm i')⁻¹) ν =>
      β (op s • show BraidingBimodule Q ((Lam ∘ ⇑(1 : Equiv.Perm (Fin (l + 2)))⁻¹) ∘
        gapSkip (0 : Fin (l + 1))) (crossingPerm i') ν from x))
      (cast_relabelEquiv (restLabels_crossingPerm Lam hi) b).symm
  -- the cups as induced modules
  obtain ⟨κ₀, hκ₀, hl₀, hκgen₀⟩ := exists_inducedBridge hQ Lam hg
    (w := (1 : Equiv.Perm (Fin (l + 2)))) rfl rfl hν (size_wholeWeight μ g) hcap
  let p₀ : (cupBimodule C Q D w₀ Lam (0 : Fin (l + 1)) ν).carrier :=
    frontClass C Q D w₀ Lam ν 1
  have hp₀' := frontClass_one_mem_deg (C := C) (Q := Q) (D := D) (w₀ := w₀) (ν := ν) Lam
    (w := (1 : Equiv.Perm (Fin (l + 2)))) rfl
  let κ : (cupBimodule C Q D w₀ Lam (0 : Fin (l + 1)) ν).carrier ≃+ _ := κ₀
  have hκ : ∀ (t : TensorProductAlgebra Q Lam (ν + capContent C w₀ Lam (0 : Fin (l + 1))))
      (a : (isIdempotentElem_wholeIdem hQ Lam μ g 1).Corner) x,
      cornerVal (α t) = π (cornerVal a) → κ (op t • x) = op a • κ x := fun t a x h =>
    hκ₀ t a x ((cornerVal_cornerCast hu1.symm _).symm.trans h)
  obtain ⟨κ', hκ', hl', hκgen'⟩ :=
    exists_inducedBridge hQ Lam hg h₀ h₁ hν (size_wholeWeight μ g) hcap'
  let p₁ : (cupBimodule C Q D w₀ (Lam ∘ ⇑(crossingPerm i)⁻¹) (0 : Fin (l + 1)) ν).carrier :=
    frontClass C Q D w₀ (Lam ∘ ⇑(crossingPerm i)⁻¹) ν 1
  have hp₁ := frontClass_one_mem_deg (C := C) (Q := Q) (D := D) (w₀ := w₀) (ν := ν) Lam h₀
  obtain ⟨φ, hφl, hφr, hφdeg⟩ := exists_castBimodule_addEquiv (C := C) (D := D) e eν
    (cupBimodule C Q D w₀ (Lam ∘ ⇑(crossingPerm i)⁻¹) (0 : Fin (l + 1)) ν)
  -- the exactness in the frame
  have hnd := fun (w : Equiv.Perm (Fin (l + 2))) (a : w 0 = 0) (b : w 1 = 1) =>
    nodup_wholeOrder (I := I) (w := w) a b
  have hY := fun t =>
    (hasExactPull_restCut_E hQ.toOther Lam μ (List.Nodup.of_append_right (hnd 1 rfl rfl)) t).1
  have hfE : @Multiset.filter _ (· ∈ redColours I (l + 2)) (fun a => Classical.propDecidable _)
      (Finsupp.toMultiset (endsWeight l g)) =
      ((endsOrder I l : List (I ⊕ Fin (l + 2))) : Multiset (I ⊕ Fin (l + 2))) := by
    convert filter_endsWeight (l := l) g
  have hfR : @Multiset.filter _ (· ∈ redColours I (l + 2)) (fun a => Classical.propDecidable _)
      (Finsupp.toMultiset (restWeight l μ)) =
      ((orderList (restEmb (1 : Equiv.Perm (Fin (l + 2)))) : List (I ⊕ Fin (l + 2))) :
        Multiset (I ⊕ Fin (l + 2))) := by
    convert filter_restWeight (l := l) (w := 1) μ rfl rfl
  have hfRτ : @Multiset.filter _ (· ∈ redColours I (l + 2)) (fun a => Classical.propDecidable _)
      (Finsupp.toMultiset (restWeight l μ)) =
      ((orderList (restEmb (crossingPerm i)) : List (I ⊕ Fin (l + 2))) :
        Multiset (I ⊕ Fin (l + 2))) := by convert filter_restWeight (l := l) μ h₀ h₁
  have hle := firstBlock_mul_orderIdem (P := finP hQ.toOther Lam) (ν := endsWeight l g)
    (ν' := restWeight l μ) (S := redColours I (l + 2)) (σ₀ := endsOrder I l)
    (σ := orderList (restEmb (1 : Equiv.Perm (Fin (l + 2)))))
  have hsurj : Function.Surjective π := fun y => by
    obtain ⟨r, hr⟩ := RedCut.cutMap_surjective
      (RedCut.blockValue hQ.toOther Lam (size_wholeWeight μ g) y)
    exact ⟨r, (congrArg (RedCut.cutProj hQ.toOther Lam (size_wholeWeight μ g)) hr).trans
      (RedCut.cutProj_blockValue _ y)⟩
  have hπ : HasExactPull π he hge := RedStrip.hasExactPull_toBlock _ (hnd 1 rfl rfl) _
  have hacyc : IsTorAcyclic (TensorProductAlgebra Q Lam (ν + capContent C w₀ Lam (0 : Fin (l + 1))))
      (cupBimodule C Q D w₀ Lam (0 : Fin (l + 1)) ν).carrier
      (crossingBimodule C D Q Lam i (ν + capContent C w₀ Lam (0 : Fin (l + 1)))).carrier := by
    refine isTorAcyclic_frame (hπ₁ := restCut_smul) α βB hBl hle.1 hle.2 hπ κ
      (fun t a h x => hκ t a x h) ?_ ?_
    · exact isTorAcyclic_firstBlock hfE hfR
        (hnd 1 rfl rfl) fun t _ => hY t
    · exact isTorAcyclic_firstBlock hfE hfRτ
        (hnd _ h₀ h₁) fun t _ => hY t
  refine ⟨hacyc, isTorAcyclic_castBimodule_of_projective _ e eν _
    (projective_cupBimodule_zero rfl hcap'), ?_⟩
  obtain ⟨Θ, hΘl, hΘr, hΘv⟩ := exists_frameExchange (hπ₁ := restCut_smul)
    (T' := TensorProductAlgebra Q (Lam ∘ gapSkip (0 : Fin (l + 1))) ν) α βB hBl hle.1 hle.2 hπ
    ατ α₁ α₁τ hBr βW hβl hWr
    hsurj restCut_surjective
    (RedCut.hasExactPull_centralPart_cutMap _ _ (List.Nodup.of_append_right (hnd 1 rfl rfl)) _)
    (pushHom_firstBlock_bijective hfE hfRτ
      (hnd _ h₀ h₁))
    κ (φ.trans κ')
    (fun t a h x => hκ t a x h)
    (fun b a h x => by
      rw [AddEquiv.trans_apply, hφr]
      refine hκ' _ a _ (Eq.trans ?_ ((cornerVal_cornerCast huτ.symm _).symm.trans h))
      exact congrArg cornerVal (algebraValue_relabelEquiv hQ Lam (crossingPerm i) eν.symm _ hν₂ b))
    (fun t b y z => hl₀ t b y z)
    (fun t b y z => by
      refine φ.injective ((hφl t (φ.symm (κ'.symm _))).trans ?_)
      refine (congrArg (relabelEquiv Q e.symm rfl t • ·) (φ.apply_symm_apply _)).trans ?_
      exact (hl' (relabelEquiv Q e.symm rfl t) b y z).trans (φ.apply_symm_apply _).symm)
  refine nonempty_prodBimodule_iso_of_generators Θ hΘl hΘr
    (p₀ := φ.symm p₁) (d := -(D * boxShift C w₀ (Lam 0) : ℤ)) ?_ ?_
    (fun t : {t : StendhalTriple (Lam ∘ gapSkip (0 : Fin (l + 1))) ν // IsJoined i' t} =>
      RedStrip.bareCrossing Q i' t.1)
    (fun _ => -(FoamCat.Webster.redPair C D (Lam ∘ gapSkip (0 : Fin (l + 1))) (lo i')
      (KLRAlgebra.hi i')))
    (fun t => RedStrip.bareCrossing_mem_deg i' t.1) (fun y => ?_) fun t => ?_
  · exact (hφdeg _ _).2 (by rw [φ.apply_symm_apply]; exact hp₁)
  · intro y
    obtain ⟨b, hb'⟩ := frontClass_surjective hν (capContent_comp Lam g hg h₀) hQ hcap' (φ y)
    have hb : op b • p₁ = φ y := (belowAction_frontClass (lamPlus := Lam ∘ ⇑(crossingPerm i)⁻¹)
      b 1).trans ((congrArg _ (one_mul b)).trans hb')
    refine ⟨relabelEquiv Q rfl eν b, φ.injective ?_⟩
    rw [← hb]
    exact (hφr _ _).trans (congrArg₂ (fun s x => op s • x) (relabelEquiv_symm_apply eν b)
      (φ.apply_symm_apply p₁))
  · refine AddSubgroup.closure_mono ?_ (RedStrip.mem_closure_bareCrossing Q i' y)
    rintro _ ⟨z, rfl⟩
    exact ⟨z.1, z.2.1, z.2.2, rfl⟩
  · obtain ⟨x, hx, hx', hxv, y, hy, hyv⟩ := exists_crossingBelow (D := D) hQ Lam hν hν₂ hi t.1 t.2
    let xs : Strip (NonUnitalRingHom.id _) he₁ (NonUnitalRingHom.id _) hg₁ := Strip.mk x hx hx'
    let f₀ := blockOrder (finP hQ.toOther Lam) (endsWeight l g) (redColours I (l + 2))
      (endsOrder I l)
    let j := firstBlock (finP hQ.toOther Lam) (endsWeight l g) (restWeight l μ)
    have hle' := firstBlock_mul_orderIdem (P := finP hQ.toOther Lam) (ν := endsWeight l g)
      (ν' := restWeight l μ) (S := redColours I (l + 2)) (σ₀ := endsOrder I l)
      (σ := orderList (restEmb (crossingPerm i)))
    have hpair := isIdempotentElem_pairIdem hQ Lam μ g (crossingPerm i)
    let r : Strip j hpair (NonUnitalRingHom.id _) hge :=
      Strip.mk (j (pairIdem hQ Lam μ g (crossingPerm i))) (by rw [← map_mul, hpair.eq]) hle'.1
    have hΘc := hΘv (RedStrip.bareCrossing Q i' t.1) (φ.symm p₁) p₀ y
      (boxGen C Q hQ Lam g D w₀ hg) xs r
      ((congrArg κ' (φ.apply_symm_apply p₁)).trans hκgen')
      hκgen₀ (hβval _ x hx hx' hxv) ?_
    · refine (congrArg (· ∈ _) hΘc).mpr ?_
      refine AddSubgroup.subset_closure ⟨-(D * boxShift C w₀ (Lam 0) : ℤ), _, p₀, hp₀', y, hy,
        ?_, rfl⟩
      rw [show redPair C D (Lam ∘ gapSkip (0 : Fin (l + 1))) (lo i') (KLRAlgebra.hi i') =
        redPair C D Lam (lo i) (KLRAlgebra.hi i) from redPair_restEmb Lam hi]
      ring
    · refine hyv.trans (congrArg π ?_)
      show j (f₀ ⊗ₜ[k] x) = j (f₀ ⊗ₜ[k] x) * j (f₀ ⊗ₜ[k] restOrderIdem hQ Lam μ (crossingPerm i))
      rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, hx',
        (isIdempotentElem_blockOrder _ _ _ _).eq]

variable (C Q D w₀) in
/-- **A crossing passes a cup of a weight and its dual at the first place that it avoids.** -/
theorem productsAgree_crossing_cup_front [DecidableEq I] (hw : C.IsLongestWord w₀)
    (lam : Fin (l + 2) → I → ℕ) (j : Fin (l + 1)) (i : Fin (l + 2 - 1)) (i' : Fin (l - 1))
    (ν : Multiset I) (hj : (j : ℕ) = 0) (hi : (i' : ℕ) + 2 = i)
    (hdual : lam j.succ = dualWeight C w₀ (lam j.castSucc))
    (e : (lam ∘ ⇑(crossingPerm i)⁻¹) ∘ gapSkip j = (lam ∘ gapSkip j) ∘ ⇑(crossingPerm i')⁻¹)
    (eν : ν + capContent C w₀ (lam ∘ ⇑(crossingPerm i)⁻¹) j = ν + capContent C w₀ lam j) :
    ProductsAgree (cupBimodule C Q D w₀ lam j ν)
      (crossingBimodule C D Q lam i (ν + capContent C w₀ lam j))
      (crossingBimodule C D Q (lam ∘ gapSkip j) i' ν)
      (castBimodule e rfl rfl eν (cupBimodule C Q D w₀ (lam ∘ ⇑(crossingPerm i)⁻¹) j ν)) := by
  obtain rfl : ‹DecidableEq I› = Classical.decEq I := Subsingleton.elim _ _
  obtain rfl : j = 0 := Fin.ext hj
  have h₀ := crossingPerm_apply_zero (l := l) (i := i) (by omega)
  have h₁ := crossingPerm_apply_one (l := l) (i := i) (by omega)
  refine productsAgree_crossing_cup_zero (Fact.out : IsParameterPolynomials C Q) lam
    (Multiset.toFinsupp_toMultiset ν) (Multiset.toFinsupp_toMultiset _) i i' hi
    (hasCapModules_of_isLongestWord C Q D w₀ _ 0 hw hdual ν)
    (hasCapModules_of_isLongestWord C Q D w₀ _ 0 hw ?_ ν) e eν
  show lam ((crossingPerm i)⁻¹ 1) = dualWeight C w₀ (lam ((crossingPerm i)⁻¹ 0))
  rw [inv_apply_one h₁, inv_apply_zero h₀]
  exact hdual

end FloerLinks.Webster.CupFirst

end
