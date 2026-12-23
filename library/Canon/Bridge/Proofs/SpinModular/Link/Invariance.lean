import Canon.Bridge.Proofs.SpinModular.Link.Apart
import Canon.Bridge.Proofs.SpinModular.Link.Fourier
import Canon.Bridge.Proofs.SpinModular.Link.GradedVanishing
import Canon.Bridge.Proofs.SpinModular.Link.LoopFamily
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.JoinTubes

/-!
# Graded values of two links with one Kirby value beside loops

Loops of braiding classes beside a link in the Kirby colour split its value by the degrees of the
components, each part multiplied by characters of the linking numbers with the loops.  If the
loops are meridians of a first link and the values beside the corresponding loops agree for two
links, Fourier inversion expresses the graded values of the first by those of the second.

## Main results

* `Canon.SpinModular.valueWithLoops_loops_eq_sum`
* `Canon.SpinModular.gradedValue_eq_of_loopValues`
-/

noncomputable section

open CategoryTheory MonoidalCategory Function Set
open scoped Manifold

universe v u

namespace Canon.SpinModular

open RibbonValue SpatialFramedLink

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [BraidedCategory C]
  [RibbonCategory C] [IsFusionCategory ℂ C] [∀ s : SimpleClass C, HasScalarEnd_o ℂ s.rep]
  [Fintype (SimpleClass C)] {G : Type*} [AddCommGroup G] {deg : SimpleClass C → G} {c : G}
  {K F : SpatialFramedLink}

omit [Abelian C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C]
  [RibbonCategory C] [IsFusionCategory ℂ C] [∀ s : SimpleClass C, HasScalarEnd_o ℂ s.rep]
  [Fintype (SimpleClass C)] in
/-- A link is disjoint from the loops beside it when they are apart. -/
theorem disjoint_withLoops_of_isApart (h : K.IsApart F) (col : Fin K.numComponents → C) :
    Disjoint F.toFramedLink.image
      (withLoops (emptyGraph C) K.toFramedLink col (disjoint_emptyGraph _)).1.image := by
  exact (disjoint_union_right.2 ⟨(disjoint_image_of_isApart h).symm,
    disjoint_emptyGraph (C := C) F.toFramedLink⟩).mono_right (le_of_eq (image_withLoops _ _ _ _))

/-- The exponent of a loop: the framing number times `c` and the degrees weighted by the linking
numbers. -/
def loopExponent (h : K.IsApart F) (c : G) (v : Fin F.numComponents → G)
    (i : Fin K.numComponents) : G :=
  K.framingNumber i • c + ∑ l, loopLinking h i l • v l

/-- A coloured link beside loops of braiding classes. -/
theorem value_loops_loops (hS : IsUnit (sMatrix ℂ C)) (hdeg : IsDegree ℂ deg)
    (h : K.IsApart F) (χ : Fin K.numComponents → AddChar G ℂ)
    (J : Fin K.numComponents → SimpleClass C) (hJ : ∀ i, IsBraidingClass deg (χ i) (J i))
    (hd : ∀ i, deg (J i) = 0) (hθ : ∀ i, twistScalar ℂ (J i).rep = χ i c)
    (f : Fin F.numComponents → SimpleClass C) :
    value ℂ (withLoops (withLoops (emptyGraph C) K.toFramedLink (fun i => (J i).rep)
        (disjoint_emptyGraph _)) F.toFramedLink ((fun s : SimpleClass C => s.rep) ∘ f)
        (disjoint_withLoops_of_isApart h _)) =
      (∏ i, qdim ℂ (J i).rep * χ i (loopExponent h c (deg ∘ f) i)) *
        value ℂ (withLoops (emptyGraph C) F.toFramedLink (fun l => (f l).rep)
          (disjoint_emptyGraph _)) := by
  classical
  set U := K.join F h
  let p : Fin K.numComponents ↪ Fin U.numComponents :=
    ⟨Fin.castAdd F.numComponents, Fin.castAdd_injective _ _⟩
  let q : Fin F.numComponents ↪ Fin U.numComponents :=
    ⟨Fin.natAdd K.numComponents, Fin.natAdd_injective _ _⟩
  have hpq : ∀ l, l ∈ range q ↔ l ∉ range p := fun l => by
    induction l using Fin.addCases with
    | left i =>
      refine ⟨fun ⟨j, hj⟩ => absurd (congrArg Fin.val hj)
          (by show K.numComponents + (j : ℕ) ≠ i; have := i.isLt; omega),
        fun hn => absurd ⟨i, rfl⟩ hn⟩
    | right j =>
      refine ⟨fun _ ⟨i, hi⟩ => absurd (congrArg Fin.val hi)
          (by show (i : ℕ) ≠ K.numComponents + j; have := i.isLt; omega),
        fun _ => ⟨j, rfl⟩⟩
  let col : Fin U.numComponents → SimpleClass C := Fin.append J f
  have hcp : ∀ i, col (p i) = J i := fun i => Fin.append_left J f i
  have hcq : ∀ l, col (q l) = f l := fun l => Fin.append_right J f l
  have hmain := value_loops_braidingClasses (by convert hS) hdeg c _ U p q hpq col χ
    (fun i => by rw [hcp]; exact hJ i) (fun i => by rw [hcp]; exact hd i)
    (fun i => by rw [hcp]; exact hθ i)
  have hiso := withLoops_withLoops_isIsotopic (G := emptyGraph C) (L := U.toFramedLink)
    (L₁ := K.toFramedLink) (L₂ := F.toFramedLink) finSumFinEquiv.symm (fun l => ?_)
    (fun i => (J i).rep) ((fun s : SimpleClass C => s.rep) ∘ f) (disjoint_emptyGraph _)
    (disjoint_emptyGraph _) (disjoint_withLoops_of_isApart h _)
  · have h3 : (∏ i, qdim ℂ (col (p i)).rep *
        χ i (U.framingNumber (p i) • c + ∑ l, U.linkingMatrix (p i) (q l) • deg (col (q l)))) =
        ∏ i, qdim ℂ (J i).rep * χ i (loopExponent h c (deg ∘ f) i) :=
      Finset.prod_congr rfl fun i _ => by
        have hfr : U.framingNumber (p i) = K.framingNumber i :=
          SpatialFramedLink.framingNumber_join_left h i
        simp only [hcp, hcq, hfr]
        rfl
    have hcolq : (fun l => (col (q l)).rep) = fun l => (f l).rep :=
      funext fun l => congrArg SimpleClass.rep (hcq l)
    have hb : ∀ l, F.toFramedLink.band ((Equiv.refl (Fin F.numComponents)) l) =
        (U.selectComponents q).toFramedLink.band l := fun l => funext fun t => by
      show (⟨F.curve l t, F.framing l t⟩ : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) =
        ⟨U.curve (q l) t, U.framing (q l) t⟩
      rw [show U.curve (q l) = F.curve l from join_curve_right h l,
        show U.framing (q l) = F.framing l from join_framing_right h l]
    have h2 := value_eq_of_isIsotopic (k := ℂ) (withLoops_isIsotopic_reindex (G := emptyGraph C)
      (L := (U.selectComponents q).toFramedLink) (L' := F.toFramedLink)
      (Equiv.refl (Fin F.numComponents)) hb (fun l => (col (q l)).rep)
      (disjoint_emptyGraph _) (disjoint_emptyGraph _))
    rw [h3] at hmain
    refine (value_eq_of_isIsotopic hiso).symm.trans (Eq.trans ?_
      (hmain.trans (congrArg _ (h2.trans ?_))))
    · congr 2
      funext l
      induction l using Fin.addCases with
      | left i =>
        show Sum.elim _ _ (finSumFinEquiv.symm (Fin.castAdd F.numComponents i)) = (col (p i)).rep
        rw [finSumFinEquiv_symm_apply_castAdd, hcp]
        rfl
      | right j =>
        show Sum.elim _ _ (finSumFinEquiv.symm (Fin.natAdd K.numComponents j)) = (col (q j)).rep
        rw [finSumFinEquiv_symm_apply_natAdd, hcq]
        rfl
    · congr 2
  · induction l using Fin.addCases with
    | left i =>
      refine Eq.trans ?_ (congrArg (Sum.elim K.toFramedLink.band F.toFramedLink.band)
        (finSumFinEquiv_symm_apply_castAdd (n := F.numComponents) i)).symm
      funext t
      show (⟨U.curve (p i) t, U.framing (p i) t⟩ :
        TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) = ⟨K.curve i t, K.framing i t⟩
      rw [show U.curve (p i) = K.curve i from join_curve_left h i,
        show U.framing (p i) = K.framing i from join_framing_left h i]
    | right j =>
      refine Eq.trans ?_ (congrArg (Sum.elim K.toFramedLink.band F.toFramedLink.band)
        (finSumFinEquiv_symm_apply_natAdd (m := K.numComponents) j)).symm
      funext t
      show (⟨U.curve (q j) t, U.framing (q j) t⟩ :
        TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) = ⟨F.curve j t, F.framing j t⟩
      rw [show U.curve (q j) = F.curve j from join_curve_right h j,
        show U.framing (q j) = F.framing j from join_framing_right h j]

/-- **A link in the Kirby colour beside loops of braiding classes.** -/
theorem valueWithLoops_loops_eq_sum [Fintype G] (hS : IsUnit (sMatrix ℂ C)) (hdeg : IsDegree ℂ deg)
    (h : K.IsApart F) (χ : Fin K.numComponents → AddChar G ℂ)
    (J : Fin K.numComponents → SimpleClass C) (hJ : ∀ i, IsBraidingClass deg (χ i) (J i))
    (hd : ∀ i, deg (J i) = 0) (hθ : ∀ i, twistScalar ℂ (J i).rep = χ i c) :
    valueWithLoops ℂ (withLoops (emptyGraph C) K.toFramedLink (fun i => (J i).rep)
        (disjoint_emptyGraph _)) F.toFramedLink (fun s : SimpleClass C => s.rep)
        (fun _ s => qdim ℂ s.rep) =
      (∏ i, qdim ℂ (J i).rep) * ∑ v : Fin F.numComponents → G,
        (∏ i, χ i (loopExponent h c v i)) *
          weightedValue ℂ F (fun s : SimpleClass C => s.rep)
            fun l => degreeWeight ℂ deg (v l) := by
  classical
  have hdis := disjoint_withLoops_of_isApart h (fun i => (J i).rep)
  refine (valueWithLoops_of_disjoint hdis _ _).trans ?_
  set val : (Fin F.numComponents → SimpleClass C) → ℂ := fun f =>
    value ℂ (withLoops (emptyGraph C) F.toFramedLink (fun l => (f l).rep) (disjoint_emptyGraph _))
    with hval
  refine (Finset.sum_congr rfl fun f _ => congrArg _ (value_loops_loops hS hdeg h χ J hJ hd hθ f)).trans ?_
  simp only [Finset.prod_mul_distrib]
  rw [Finset.mul_sum]
  refine Eq.trans ?_ (Finset.sum_congr rfl fun v _ => congrArg _ (congrArg _
    (valueWithLoops_of_disjoint (disjoint_emptyGraph F.toFramedLink) _ _).symm))
  simp only [Finset.mul_sum]
  refine Eq.trans ?_ Finset.sum_comm
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Fintype.sum_eq_single (deg ∘ f) fun v hv => ?_]
  · have key : ∀ a b c d w : ℂ, w = a → a * (b * c * d) = b * (c * (w * d)) :=
      fun a b c d w hw => by subst hw; ring
    exact key _ _ _ _ _ (Finset.prod_congr rfl fun l _ => if_pos rfl)
  · obtain ⟨l, hl⟩ := ne_iff.1 hv
    exact mul_eq_zero_of_right _ (mul_eq_zero_of_right _ (mul_eq_zero_of_left
      (Finset.prod_eq_zero (Finset.mem_univ l) (if_neg fun e => hl e.symm)) _))

variable {K' F' : SpatialFramedLink}

/-- The normalisation of a link. -/
def linkNorm (D : ℂ) (L : SpatialFramedLink) : ℂ :=
  (D ^ (L.numComponents + 1))⁻¹ * (gaussSumInv ℂ C / D) ^ ((L.sigmaPos : ℤ) - L.sigmaNeg)

/-- **Graded values from values beside loops.** The loops `K` link the components of `F` one by
one with signs; the loops `K'` beside `F'` correspond to them.  If the values with the links in the
Kirby colour agree and, on the solutions of the linking equations of `F'`, the exponents of `K'`
are those of `K` at `v` only at `v'`, the graded values at `v` and `v'` agree. -/
theorem gradedValue_eq_of_loopValues [Fintype G] (hS : IsUnit (sMatrix ℂ C))
    (hdeg : IsDegree ℂ deg) (J : AddChar G ℂ → SimpleClass C)
    (hJ : ∀ χ, IsBraidingClass deg χ (J χ)) (hd : ∀ χ, deg (J χ) = 0)
    (hθ : ∀ χ, twistScalar ℂ (J χ).rep = χ c) (D : ℂ) (h : K.IsApart F) (h' : K'.IsApart F')
    (e : Fin K.numComponents ≃ Fin K'.numComponents)
    (ν : Fin K.numComponents ≃ Fin F.numComponents) (ε : Fin K.numComponents → ℤ)
    (hε : ∀ i, ε i * ε i = 1) (hlk : ∀ i l, loopLinking h i l = if l = ν i then ε i else 0)
    (hval : ∀ col : Fin K.numComponents → SimpleClass C,
      linkNorm (C := C) D F * valueWithLoops ℂ (withLoops (emptyGraph C) K.toFramedLink
          (fun i => (col i).rep) (disjoint_emptyGraph _)) F.toFramedLink
          (fun s : SimpleClass C => s.rep) (fun _ s => qdim ℂ s.rep) =
        linkNorm (C := C) D F' * valueWithLoops ℂ (withLoops (emptyGraph C) K'.toFramedLink
          (fun i => (col (e.symm i)).rep) (disjoint_emptyGraph _)) F'.toFramedLink
          (fun s : SimpleClass C => s.rep) (fun _ s => qdim ℂ s.rep))
    (v : Fin F.numComponents → G) (v' : Fin F'.numComponents → G)
    (hv' : ∀ i, loopExponent h' c v' (e i) = loopExponent h c v i)
    (huniq : ∀ w, (∀ i, ∑ l, F'.linkingMatrix i l • w l + F'.framingNumber i • c = 0) →
      (∀ i, loopExponent h' c w (e i) = loopExponent h c v i) → w = v') :
    gradedValue ℂ D deg F v = gradedValue ℂ D deg F' v' := by
  classical
  have hexp : ∀ w i, loopExponent h c w i = K.framingNumber i • c + ε i • w (ν i) := fun w i => by
    simp [loopExponent, hlk, ite_smul, Finset.sum_ite_eq']
  let A : (Fin F.numComponents → G) → Fin K.numComponents → G := fun w => loopExponent h c w
  have hA : Bijective A := by
    refine bijective_iff_has_inverse.2
      ⟨fun u l => ε (ν.symm l) • (u (ν.symm l) - K.framingNumber (ν.symm l) • c),
        fun w => funext fun l => ?_, fun u => funext fun i => ?_⟩
    · simp only [A, hexp, add_sub_cancel_left, smul_smul, hε, one_smul, Equiv.apply_symm_apply]
    · simp only [A, hexp, Equiv.symm_apply_apply, smul_smul, hε, one_smul, add_sub_cancel]
  let E := Equiv.ofBijective A hA
  have hE : ∀ u, loopExponent h c (E.symm u) = u := fun u => E.apply_symm_apply u
  have hgr : ∀ (L : SpatialFramedLink) (w : Fin L.numComponents → G), gradedValue ℂ D deg L w =
      linkNorm (C := C) D L * weightedValue ℂ L (fun s : SimpleClass C => s.rep)
        fun l => degreeWeight ℂ deg (w l) := fun _ _ => rfl
  have hchar : ∀ χ : Fin K.numComponents → AddChar G ℂ,
      ∑ u, (∏ i, χ i (u i)) * gradedValue ℂ D deg F (E.symm u) =
        ∑ w, (∏ i, χ i (loopExponent h' c w (e i))) * gradedValue ℂ D deg F' w := by
    intro χ
    have h0 : ∏ i, qdim ℂ (J (χ i)).rep ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ => qdim_simple_ne_zero _
    have h1 := hval fun i => J (χ i)
    rw [valueWithLoops_loops_eq_sum hS hdeg h χ (fun i => J (χ i)) (fun i => hJ _) (fun i => hd _)
        (fun i => hθ _),
      valueWithLoops_loops_eq_sum hS hdeg h' (fun i => χ (e.symm i)) (fun i => J (χ (e.symm i)))
        (fun i => hJ _) (fun i => hd _) (fun i => hθ _),
      show (∏ i, qdim ℂ (J (χ (e.symm i))).rep) = ∏ i, qdim ℂ (J (χ i)).rep from
        e.symm.prod_comp fun i => qdim ℂ (J (χ i)).rep] at h1
    simp only [mul_left_comm (linkNorm _ _) (∏ i, qdim ℂ (J (χ i)).rep)] at h1
    have h2 := mul_left_cancel₀ h0 h1
    simp only [Finset.mul_sum, mul_left_comm (linkNorm _ _), ← hgr] at h2
    refine Eq.trans ?_ (h2.trans (Finset.sum_congr rfl fun w _ => congrArg (· * _) ?_))
    · exact (Equiv.sum_comp E.symm fun w => (∏ i, χ i (loopExponent h c w i)) *
        gradedValue ℂ D deg F w).symm.trans
          (Finset.sum_congr rfl fun u _ => by rw [hE]) |>.symm
    · rw [← e.prod_comp]
      simp
  have hinv := eq_sum_of_forall_char (fun u => gradedValue ℂ D deg F (E.symm u))
    (fun w => gradedValue ℂ D deg F' w) (fun w i => loopExponent h' c w (e i)) hchar (A v)
  rw [show E.symm (A v) = v from E.symm_apply_apply v] at hinv
  rw [hinv]
  refine Finset.sum_eq_single v' (fun w hw hne => ?_) fun hn => ?_
  · refine gradedValue_eq_zero hS hdeg J hJ c hd hθ D w fun hsol => hne ?_
    exact huniq w hsol fun i => congrFun (Finset.mem_filter.1 hw).2 i
  · refine absurd ?_ hn
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ v', funext hv'⟩

end Canon.SpinModular

end
