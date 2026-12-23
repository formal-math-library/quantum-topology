import Canon.HigherCat.NFold
import Canon.Lemmas.AdditionalLemmas.PBordSegal.Straighten

/-!
# Bordisms that are cut everywhere in one direction

A family of embedded bordisms with a single interval in the direction `i` is cut everywhere in this
direction, so its intervals in the later directions may be replaced by any others. Hence the spaces
of such families do not depend on the numbers of intervals in the later directions: the spaces of
embedded bordisms are essentially constant behind a `0`.

## Main definitions

* `AdditionalLemmas.PBordSegal.restrict`: the part of a family over a smaller box, with other intervals.

## Main results

* `AdditionalLemmas.PBordSegal.isEssentiallyConstant_freeze_of_mk_eq`: essential constancy in general.
* `AdditionalLemmas.PBordSegal.isEssentiallyConstant_freeze`: essential constancy behind a `0`.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord Set

namespace AdditionalLemmas.PBordSegal

variable {r n d l : ℕ} {k k' : Fin d → ℕ}

/-- Where a family is cut in an earlier direction, it submerses onto the later box coordinates. -/
theorem isSubmersiveOnAt_of_cut (σ : PBordSimplex r n d k l) {x : HigherBord.Total r d l}
    (hx : x ∈ σ.M) {j j' : Fin d} (hj : j' ≤ j) (h : x.2.1 j' ∈ cuts (σ.I j') x.2.2) :
    IsSubmersiveOnAt (n + l) (Total.toAmbient '' σ.M) (cutProj r d l j)
      (Submodule.prod ⊤ (simplexDirection l)) x.toAmbient := by
  obtain ⟨c, F, hc, hF, h1, h2⟩ := exists_equation σ hx
  refine ⟨⟨x, hx, rfl⟩, c, F, hc, hF, fun e he => ⟨trivial, (mem_simplexDirection _).2 (h1 e he)⟩,
    fun w hw => ?_⟩
  obtain ⟨e, he, hev, het⟩ := h2 (fun i => open scoped Classical in
    if h : j ≤ i then w.1 ⟨i, h⟩ else 0) w.2 ((mem_simplexDirection _).1 hw.2)
  exact ⟨e, he, Prod.ext (funext fun i => (het i j' (hj.trans i.2) h).trans (dif_pos i.2)) hev⟩

/-- The part of a family over a smaller box, with other intervals. -/
def restrict (σ : PBordSimplex r n d k l) (K : ∀ j, IntSimplex (k' j) l)
    (hK : boxFamily K ⊆ boxFamily σ.I) (hcut : ∀ x ∈ σ.M, ∀ j, x.2.1 j ∈ cuts (K j) x.2.2 →
      ∃ j' ≤ j, x.2.1 j' ∈ cuts (σ.I j') x.2.2) : PBordSimplex r n d k' l where
  I := K
  M := σ.M ∩ Prod.snd ⁻¹' boxFamily K
  subset_box x hx := hx.2
  isBounded := σ.simplicial_isBounded _
  isClosed x hx hbox := ⟨σ.isClosed x (closure_mono inter_subset_left hx) (hK hbox), hbox⟩
  proper C hC hCc := by
    rw [inter_assoc, ← preimage_inter, inter_eq_right.2 hC]
    exact σ.proper C (hC.trans hK) hCc
  submersion x hx := σ.simplicial_submersion K x hx.1 hx.2
  cut_submersive j c x hx ha hb := by
    obtain ⟨W, hWo, hW⟩ := exists_isOpen_ambient_box r K
    obtain ⟨j', hj, h⟩ := hcut x hx.1 j (mem_iUnion.2 ⟨c, ha, hb⟩)
    rw [Total.image_inter_box σ.M K hW]
    exact (isSubmersiveOnAt_of_cut σ hx.1 hj h).inter_open hWo ((hW x).2 hx.2)

/-- The convex combination begins with the first family. -/
theorem mix_zero {k : ℕ} (I J : IntSimplex k l) : mix _ (ExtSimplex.isSmooth_const 0) I J = I :=
  IntSimplex.ext (funext fun c => funext fun s => by simp [mix])
    (funext fun c => funext fun s => by simp [mix])

/-- The convex combination ends with the second family. -/
theorem mix_one {k : ℕ} (I J : IntSimplex k l) : mix _ (ExtSimplex.isSmooth_const 1) I J = J :=
  IntSimplex.ext (funext fun c => funext fun s => by simp [mix])
    (funext fun c => funext fun s => by simp [mix])

/-- The convex combination of a family with itself is the family. -/
theorem mix_self {k : ℕ} {τ : ExtSimplex l → ℝ} (hτ : ExtSimplex.IsSmooth τ) (I : IntSimplex k l) :
    mix τ hτ I I = I :=
  IntSimplex.ext (funext fun c => funext fun s => by simp only [mix]; ring)
    (funext fun c => funext fun s => by simp only [mix]; ring)

section Slide

variable {τ : ExtSimplex l → ℝ} (hτ : ExtSimplex.IsSmooth τ) (σ : PBordSimplex r n d k l)
  {g : ∀ j, Fin (k j + 1) →o Fin (k j + 1)} {i : Fin d} (hi : k i = 0)
  (hg : ∀ j, g j = OrderHom.id ∨ i < j)

/-- The intervals of a family that is cut everywhere in the direction `i` slide in the later
directions to a selection of them. -/
noncomputable def slide : PBordSimplex r n d k l :=
  restrict σ (fun j => mix τ hτ (σ.I j) ((σ.I j).reindex (g j)))
    (fun q hq j => by
      have h0 := Real.smoothTransition.nonneg (τ q.2)
      refine ⟨lt_of_le_of_lt ?_ (hq j).1, lt_of_lt_of_le (hq j).2 ?_⟩
      · have h := mul_nonneg h0 (sub_nonneg.2 ((σ.I j).a_mono 0 (g j 0) (Fin.zero_le _) q.2))
        simp only [mix, IntSimplex.reindex_a]
        linarith
      · have h := mul_nonneg h0 (sub_nonneg.2 ((σ.I j).b_mono (g j (Fin.last _)) _ (Fin.le_last _)
          q.2))
        simp only [mix, IntSimplex.reindex_b]
        linarith)
    fun x hx j hj => by
      rcases hg j with h | h
      · rw [h, IntSimplex.reindex_id, mix_self] at hj
        exact ⟨j, le_rfl, hj⟩
      · refine ⟨i, h.le, mem_iUnion.2 ⟨0, (σ.subset_box x hx i).1.le, ?_⟩⟩
        have h1 := (σ.subset_box x hx i).2.le
        rwa [show Fin.last (k i) = 0 from Fin.ext (by simp [hi])] at h1

/-- The slide is natural in the parameters. -/
theorem spatial_slide {m : ℕ} (f : Fin (m + 1) → Fin (l + 1)) :
    (slide hτ σ hi hg).spatial f = slide (hτ.comp_map f) (σ.spatial f) hi hg :=
  PBordSimplex.ext rfl rfl

/-- The slide begins with the family itself. -/
theorem slide_zero : slide (ExtSimplex.isSmooth_const 0) σ hi hg = σ := by
  have h : (slide (ExtSimplex.isSmooth_const 0) σ hi hg).I = σ.I := funext fun j => mix_zero _ _
  refine PBordSimplex.ext h (inter_eq_left.2 fun x hx => ?_)
  change x.2 ∈ boxFamily (slide (ExtSimplex.isSmooth_const 0) σ hi hg).I
  rw [h]
  exact σ.subset_box x hx

/-- The slide ends with the selected intervals. -/
theorem slide_one : slide (ExtSimplex.isSmooth_const 1) σ hi hg = σ.reindex g := by
  have h : (slide (ExtSimplex.isSmooth_const 1) σ hi hg).I = (σ.reindex g).I :=
    funext fun j => mix_one _ _
  exact PBordSimplex.ext h (congrArg (fun I => σ.M ∩ Prod.snd ⁻¹' boxFamily I) h)

end Slide

/-- With a single interval in the direction `i`, selections of intervals in later directions are
homotopic to the identity. -/
theorem mk_map_eq_mk_id {K : Fin d → SimplexCategory} (g : K ⟶ K) {i : Fin d} (hi : (K i).len = 0)
    (hg : ∀ j, g j = 𝟙 _ ∨ i < j) :
    HomotopyClass.mk ((PBordV r n d).map g.op) = HomotopyClass.mk (𝟙 _) := by
  have hg' : ∀ j, (g j).toOrderHom = OrderHom.id ∨ i < j := fun j =>
    (hg j).imp_left fun h => by rw [h]; rfl
  exact (mk_eq_mk_of_smooth (A := (PBordV r n d).obj (op K)) (B := (PBordV r n d).obj (op K))
    (fun σ τ hτ => slide hτ σ hi hg') (fun f σ τ hτ => spatial_slide hτ σ hi hg' _)
    (fun σ => slide_zero σ hi hg') fun σ => slide_one σ hi hg').symm

/-- A `d`-uple simplicial space is essentially constant behind a `0` if, with a single interval in
the direction `i`, selections of intervals in later directions are homotopic to the identity. -/
theorem isEssentiallyConstant_freeze_of_mk_eq {P : (Fin d → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
    (hP : ∀ {K : Fin d → SimplexCategory} (g : K ⟶ K) {i : Fin d}, (K i).len = 0 →
      (∀ j, g j = 𝟙 _ ∨ i < j) → HomotopyClass.mk (P.map g.op) = HomotopyClass.mk (𝟙 _))
    (i : Fin d) (k : Fin d → SimplexCategory) :
    IsEssentiallyConstant ((freezeFunctor i k).op ⋙ P) := fun k' => by
  let v : zeroIndex d ⟶ k' := fun j => SimplexCategory.const ⦋0⦌ (k' j) 0
  let F := freezeFunctor i k
  have hv : v ≫ toZero k' = 𝟙 _ := funext fun j => Subsingleton.elim _ _
  have hF : ∀ {G : (Fin d → SimplexCategory) ⥤ SimplexCategory} {a : SimplexCategory}
      (f : k' ⟶ k'), G = (Functor.const _).obj a → G.map f = 𝟙 _ := by
    rintro _ a f rfl
    rfl
  refine isWeakEquivalence_of_homotopyInverse _ (P.map (F.map v).op) ?_ ?_
  · change HomotopyClass.mk (P.map (F.map (toZero k')).op ≫ _) = _
    rw [← Functor.map_comp, ← op_comp, ← Functor.map_comp, hv, F.map_id, op_id, P.map_id]
    rfl
  · change HomotopyClass.mk (_ ≫ P.map (F.map (toZero k')).op) = _
    rw [← Functor.map_comp, ← op_comp, ← Functor.map_comp]
    refine hP _ (i := i) ?_ fun j => ?_
    · simp [F, freezeFunctor]
    · rcases lt_trichotomy j i with h | h | h
      · exact Or.inl (hF _ (if_pos h))
      · exact Or.inl (hF _ ((if_neg h.not_lt).trans (if_pos h)))
      · exact Or.inr h

/-- **Bordisms with a single interval in the direction `i` do not depend on the intervals in the
later directions**, up to weak equivalence. -/
theorem isEssentiallyConstant_freeze (i : Fin d) (k : Fin d → SimplexCategory) :
    IsEssentiallyConstant ((freezeFunctor i k).op ⋙ PBordV r n d) :=
  isEssentiallyConstant_freeze_of_mk_eq mk_map_eq_mk_id i k

end AdditionalLemmas.PBordSegal
