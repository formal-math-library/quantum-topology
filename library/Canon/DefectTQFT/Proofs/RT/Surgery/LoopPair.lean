/-
A pair of coupons put on a loop.
-/
import Canon.DefectTQFT.Proofs.FRS.ClosedSubstitution
import Canon.DefectTQFT.Proofs.RT.Surgery.LoopChart
import Canon.DGGPR.Proofs.Local.VariationExistence

/-!
# A pair of coupons on a loop

On a loop of one colour two coupons whose composite is a multiple of the identity may be put at
any two places: the vector is multiplied by the factor.

## Main results

* `DefectTQFT.RT.IsLoopCoords.exists_pair`: the pair and its vector.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set Function BordismB DGGPR
open DGGPR.Spanning (column columnSlab columnFigure)
open scoped Manifold ContDiff Topology Real

noncomputable section

universe v u

namespace DefectTQFT.RT

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}

/-- **A pair of coupons on a loop.**  The first stands at the heights `[0, 1/4]` of the chart, the
second at `[1/2, 1]`; between them the loop has the colour `b`. -/
theorem IsLoopCoords.exists_pair (hθ : TensorCat.IsModular k θ)
    (hD : D ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ D) {S : DecoratedSurface C}
    {B : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface S.surface}
    {T : ℝ × ℝ × ℝ → B.carrier} (hT : IsLoopCoords B.orientation T) {φ ρ : ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hsub : Icc (-1 : ℝ) 2 ⊆ I) (hφs : ContDiffOn ℝ ∞ φ I)
    (hρs : ContDiffOn ℝ ∞ ρ I) (hφd : ∀ t ∈ I, ∃ d > (0 : ℝ), HasDerivAt φ d t)
    (hφm : StrictMonoOn φ I) (hρ0 : ∀ t ∈ I, 0 < ρ t)
    (hturn : ∀ s ∈ I, ∀ t ∈ I, φ s - φ t < 2 * π) {a b : C × Bool}
    (f : RibbonDiagramB.obj (.of a) ⟶ RibbonDiagramB.obj (.of b))
    (g : RibbonDiagramB.obj (.of b) ⟶ RibbonDiagramB.obj (.of a)) (c : k)
    (hfg : f ≫ g = c • 𝟙 (RibbonDiagramB.obj (.of a))) (R : BordismFigure C B.carrier)
    (hR₁ : ∀ z ∈ R.1, z.1 ∉ (T ∘ loopMap φ ρ) '' columnSlab)
    (hR₂ : ∀ w ∈ R.2, ∀ q, w.1 q ∉ (T ∘ loopMap φ ρ) '' column) (n : ℤ)
    (M₀ : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C)) (S' := S) B)
    (hM₀ : M₀.figure = R ⊔ (loopArc T a univ, ∅)) :
    ∃ M : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C)) (S' := S) B,
      M.figure = R ⊔ (loopArc T a ((fun t => (φ t : Real.Angle)) '' Ioo 0 1)ᶜ, ∅) ⊔
          (loopArc T b ((fun t => (φ t : Real.Angle)) '' Icc (1 / 4) (1 / 2)), ∅) ⊔
          Figure.image (𝓡∂ (2 + 1)) (T ∘ loopMap (fun t => φ (t / 4)) fun t => ρ (t / 4))
            (RibbonDiagramB.coupon (.of a) (.of b) f).figure ⊔
          Figure.image (𝓡∂ (2 + 1))
            (T ∘ loopMap (fun t => φ ((1 + t) / 2)) fun t => ρ ((1 + t) / 2))
            (RibbonDiagramB.coupon (.of b) (.of a) g).figure ∧
      fillingVector Z.map Z.unit ⟨B, M, n⟩ = c • fillingVector Z.map Z.unit ⟨B, M₀, n⟩ := by
  have hrefl : CGP.IsBordismEquiv B B (Diffeomorph.refl _ _ _) :=
    ⟨fun x => B.orientation.preservesAt_id x, ⟨1, one_pos, fun _ _ => rfl⟩,
      ⟨1, one_pos, fun _ _ => rfl⟩⟩
  have hIoo : Ioo (-1 : ℝ) 2 ⊆ I := Ioo_subset_Icc_self.trans hsub
  have h01 : Icc (0 : ℝ) 1 ⊆ Ioo (-1) 2 := Icc_subset_Ioo (by norm_num) (by norm_num)
  have hφI : ∀ t ∈ Ioo (-1 : ℝ) 2, ∃ d > (0 : ℝ), HasDerivAt φ d t := fun t ht => hφd t (hIoo ht)
  have hρI : ∀ t ∈ Ioo (-1 : ℝ) 2, DifferentiableAt ℝ ρ t := fun t ht =>
    (hρs.contDiffAt (hI.mem_nhds (hIoo ht))).differentiableAt (by simp)
  have hρI0 : ∀ t ∈ Ioo (-1 : ℝ) 2, 0 < ρ t := fun t ht => hρ0 t (hIoo ht)
  have hinj : InjOn (fun t => (φ t : Real.Angle)) I := fun s hs t ht e => by
    obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 e
    have h5 : (m : ℝ) < 1 := by nlinarith [hturn s hs t ht, Real.two_pi_pos]
    have h6 : (-1 : ℝ) < m := by nlinarith [hturn t ht s hs, Real.two_pi_pos]
    norm_cast at h5 h6
    obtain rfl : m = 0 := by omega
    exact hφm.injOn hs ht (by simpa [sub_eq_zero] using hm)
  set out : Set Real.Angle := ((fun t => (φ t : Real.Angle)) '' Ioo (-1) 2)ᶜ with hout
  set E : Unit → RibbonDiagramB C (.of a) (.of a) := fun _ =>
    ((RibbonDiagramB.coupon (.of a) (.of b) f).comp (RibbonDiagramB.id (.of b))).comp
      (RibbonDiagramB.coupon (.of b) (.of a) g) with hE
  have hstart : Spanning.IsCubeFamilyIn
      (fun _ : Unit => (⟨B, M₀, n⟩ : DecoratedCobordism DecoratedSurface.empty S))
      (fun _ => RibbonDiagramB.id (.of a)) B (T ∘ loopMap φ ρ) {p | p.2.2 ∈ I}
      (R ⊔ (loopArc T a out, ∅)) n := by
    refine hT.isCubeFamilyIn (S := DecoratedSurface.empty) (S' := S) hI hsub hφs hρs hφd hφm
      (fun t ht => (hρ0 t ht).ne') hturn (fun _ : Unit => M₀) n _ ?_ ?_ fun _ => ?_
    · rintro z (hz | hz)
      · exact hR₁ z hz
      · obtain ⟨θ', hθ', _, -, _, -, _, rfl⟩ := hz
        rintro ⟨q, hq, e⟩
        exact hθ' ⟨q.2.2, hq.2, ((hT.eq_iff _ _).1 e).1⟩
    · rintro w (hw | hw) q
      exacts [hR₂ w hw q, hw.elim]
    · rw [hM₀, hT.image_columnFigure a _ hφI hρI hρI0,
        hT.image_id a (fun t ht => hφI t (h01 ht)) (fun t ht => hρI t (h01 ht))
          fun t ht => hρI0 t (h01 ht)]
      refine (congrArg (R ⊔ ·) (Prod.ext ?_ ?_)).trans (sup_assoc _ _ _).symm
      · show loopArc T a univ = loopArc T a _ ∪ (loopArc T a _ ∪ loopArc T a _)
        rw [← loopArc_union, ← loopArc_union, ← image_union,
          show Ioc (-1 : ℝ) 0 ∪ Ico 1 2 ∪ Icc 0 1 = Ioo (-1) 2 from ?_, hout, compl_union_self]
        ext t
        simp only [mem_union, mem_Ioc, mem_Ico, mem_Icc, mem_Ioo]
        constructor
        · rintro ((h | h) | h) <;> constructor <;> linarith [h.1, h.2]
        · rintro ⟨h1, h2⟩
          rcases le_or_gt t 0 with h | h
          · exact Or.inl (Or.inl ⟨h1, h⟩)
          rcases le_or_gt 1 t with h' | h'
          exacts [Or.inl (Or.inr ⟨h', h2⟩), Or.inr ⟨h.le, h'.le⟩]
      · show (∅ : Set _) = ∅ ∪ (∅ ∪ ∅)
        simp
  obtain ⟨W, hW, -⟩ := Spanning.exists_isCubeFamilyIn_of_id hstart E
  obtain ⟨ψ, hψ, -, hfig⟩ := hW.member (some ())
  let M : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C)) (S' := S) B :=
    (W ()).graph.map ψ hψ
  have hMfig : M.figure = R ⊔ (loopArc T a out, ∅) ⊔
      Figure.image (𝓡∂ (2 + 1)) (T ∘ loopMap φ ρ) (columnFigure (E ())) :=
    ((W ()).graph.figure_map ψ hψ).trans hfig
  refine ⟨M, ?_, ?_⟩
  · have hφ01 : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ φ t := fun t ht =>
      (hφI t (h01 ht)).elim fun _ h => h.2.differentiableAt
    have hρ01 : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ ρ t := fun t ht => hρI t (h01 ht)
    have hhalf : ∀ t ∈ Icc (0 : ℝ) 1, t / 2 ∈ Icc (0 : ℝ) 1 := fun t ht =>
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hsq : ∀ t ∈ Icc (0 : ℝ) 1, (1 + t) / 2 / 2 ∈ Icc (0 : ℝ) 1 := fun t ht =>
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hd2 : ∀ {ψ' : ℝ → ℝ}, (∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ ψ' t) →
        ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (fun s => ψ' (s / 2)) t := fun h t ht =>
      (h _ (hhalf t ht)).comp t (differentiableAt_id.div_const 2)
    rw [hMfig, hT.image_columnFigure a _ hφI hρI hρI0, hE, hT.image_comp _ _ hφ01 hρ01,
      hT.image_comp _ _ (hd2 hφ01) (hd2 hρ01), hT.image_id b ?_ ?_ ?_]
    · rw [show (fun t => (φ ((1 + t) / 2 / 2) : Real.Angle)) =
          (fun t => (φ t : Real.Angle)) ∘ fun t => (1 + t) / 2 / 2 from rfl, Set.image_comp,
        show (fun t : ℝ => (1 + t) / 2 / 2) '' Icc 0 1 = Icc (1 / 4) (1 / 2) from ?_,
        show (fun t : ℝ => φ (t / 2 / 2)) = fun t => φ (t / 4) from funext fun t => by ring_nf,
        show (fun t : ℝ => ρ (t / 2 / 2)) = fun t => ρ (t / 4) from funext fun t => by ring_nf]
      · have hunion : ((fun t => (φ t : Real.Angle)) '' Ioo 0 1)ᶜ =
            out ∪ (fun t => (φ t : Real.Angle)) '' (Ioc (-1) 0 ∪ Ico 1 2) := by
          ext x
          constructor
          · intro hx
            by_cases h : x ∈ (fun t => (φ t : Real.Angle)) '' Ioo (-1) 2
            · obtain ⟨t, ht, rfl⟩ := h
              refine Or.inr (mem_image_of_mem _ ?_)
              rcases le_or_gt t 0 with h' | h'
              · exact Or.inl ⟨ht.1, h'⟩
              rcases le_or_gt 1 t with h'' | h''
              exacts [Or.inr ⟨h'', ht.2⟩,
                absurd (mem_image_of_mem _ (show t ∈ Ioo 0 1 from ⟨h', h''⟩)) hx]
            · exact Or.inl h
          · rintro (hx | ⟨t, ht, rfl⟩) ⟨s, hs, e⟩
            · exact hx ⟨s, h01 (Ioo_subset_Icc_self hs), e⟩
            · have hmem : t ∈ Ioo (-1 : ℝ) 2 := by
                rcases ht with h | h <;> constructor <;> linarith [h.1, h.2]
              obtain rfl := hinj (hIoo (h01 (Ioo_subset_Icc_self hs))) (hIoo hmem) e
              rcases ht with h | h <;> linarith [h.1, h.2, hs.1, hs.2]
        rw [hunion, loopArc_union]
        simp only [Prod.ext_iff, Prod.fst_sup, Prod.snd_sup, Set.sup_eq_union]
        constructor <;> ext z <;> simp only [mem_union, mem_empty_iff_false] <;> tauto
      · rw [show (fun t : ℝ => (1 + t) / 2 / 2) = (fun t => 1 / 4 + t) ∘ fun t => 1 / 4 * t from
          funext fun t => by simp; ring, Set.image_comp,
          image_mul_left_Icc (by norm_num) zero_le_one,
          image_const_add_Icc]
        norm_num
    · intro t ht
      obtain ⟨d, hd, h⟩ := hφI _ (h01 (hsq t ht))
      exact ⟨d * (1 / 4), by positivity,
        h.comp t ((((hasDerivAt_id t).const_add 1).div_const 2).div_const 2 |>.congr_deriv
          (by norm_num))⟩
    · exact fun t ht => (hρI _ (h01 (hsq t ht))).comp t (by fun_prop)
    · exact fun t ht => hρI0 _ (h01 (hsq t ht))
  · have hfam : Spanning.IsCubeFamily
        (fun o : Option Unit => (⟨B, o.elim M₀ fun _ => M, n⟩ :
          DecoratedCobordism DecoratedSurface.empty S))
        (fun o => o.elim (RibbonDiagramB.id (.of a)) E) :=
      ⟨B, _, _, _, n, hstart.isOpen, hstart.column_subset, hstart.contMDiffOn, hstart.injOn,
        hstart.preservesAt, hstart.rest_ribbons, hstart.rest_coupons, fun o => by
          cases o with
          | none => exact hstart.member ()
          | some => exact ⟨Diffeomorph.refl _ _ _, hrefl, rfl,
              (BordismFigure.map_id_eq _).trans hMfig⟩⟩
    have h := Z.sum_smul_vector_eq_zero_of_eval hθ hD
      (fun o : Option Unit => o.elim (-c) fun _ => (1 : k)) ?_ hfam
    · simpa [Fintype.sum_option, neg_add_eq_zero, eq_comm] using h
    rw [Fintype.sum_option, Fintype.sum_unique]
    change (-c) • 𝟙 (RibbonDiagramB.obj (.of a)) + (1 : k) • ((f ≫ 𝟙 _) ≫ g) = 0
    rw [Category.comp_id, one_smul, hfg, neg_smul, neg_add_cancel]

end DefectTQFT.RT

end
