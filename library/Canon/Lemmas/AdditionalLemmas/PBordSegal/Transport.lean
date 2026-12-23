import Canon.Lemmas.AdditionalLemmas.PBordSegal.Carry
import Canon.Lemmas.AdditionalLemmas.PBordSegal.FibreInclusion

/-!
# Families of bordisms are locally constant over their objects

Families of embedded bordisms with fixed intervals are transported along the simplices of their
first objects in one direction. Hence the families with the objects at a vertex of a simplex include
into the families with the objects anywhere on it by a weak homotopy equivalence.

## Main results

* `AdditionalLemmas.PBordSegal.isWeakEquivalence_fibre_standard`: the inclusion is a weak equivalence.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord Set Limits MonoidalCategory
  CartesianMonoidalCategory

noncomputable section

namespace AdditionalLemmas.PBordSegal

variable {r n d l m : ℕ} {k k₀ : Fin d → ℕ} {i : Fin d} {J : ∀ j, IntSimplex (k j) 0} {z₀ z₁ : ℝ}
  {c : ∀ j, Fin (k₀ j + 1) →o Fin (k j + 1)}

/-! ### The move to the transported family -/

section Push

variable (hc : IsFirst i c) (hJ : IsSeparated (J i)) (hz : IsCollar (J i) z₀ z₁)
  {τ : ExtSimplex l → ℝ} (hτ : ExtSimplex.IsSmooth τ) {M : PBordSimplex r n d k l}
  (hM : M.I = fun j => still (J j) l)

/-- A height on the way to the stairs. -/
def pushed (τ : ExtSimplex l → ℝ) (x : ℝ) (s : ExtSimplex l) : ℝ :=
  (1 - Real.smoothTransition (τ s)) * x + Real.smoothTransition (τ s) * climb hz x

include hJ in
/-- The heights in the intervals stay there. -/
theorem pushed_mem {a : Fin (k i + 1)} {x : ℝ} (hx : x ∈ Ioo ((J i).a a pt) ((J i).b a pt))
    (s : ExtSimplex l) : pushed hz τ x s ∈ Ioo ((J i).a a pt) ((J i).b a pt) := by
  rw [pushed, climb_eq hJ hz hx.1.le (.inl hx.2.le)]
  exact convex_Ioo _ _ hx (stepHeight_mem _ a) (sub_nonneg.2 (Real.smoothTransition.le_one _))
    (Real.smoothTransition.nonneg _) (sub_add_cancel _ _)

include hJ hτ hM in
/-- The move to the stairs is a change of coordinates. -/
theorem isChange_push : IsChange i M.I M.I (only i (pushed hz τ)) fun _ s => s := by
  rw [hM]
  exact isChange_of_isMove (isMove_only (isMove_climb hJ hz
    (hτ.comp_contDiff Real.smoothTransition.contDiff)
    (fun s => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩)
    (fun s a => (still_a _ a s).ge) fun s a => .inl (still_b _ a s).le) fun _ _ => rfl) i

/-- The family on the way to the stairs. -/
def push : PBordSimplex r n d k l := change M (isChange_push hJ hz hτ hM)

/-- The way begins with the family itself. -/
theorem push_zero : push hJ hz (ExtSimplex.isSmooth_const 0) hM = M :=
  change_eq_self rfl fun j x s => by
    rcases eq_or_ne j i with rfl | hj
    · rw [only, Function.update_self, pushed, Real.smoothTransition.zero, sub_zero, one_mul,
        zero_mul, add_zero]
    · rw [only, Function.update_of_ne hj]

/-- The way is natural in the parameters. -/
theorem spatial_push {l' : ℕ} (f : Fin (l' + 1) → Fin (l + 1))
    (hM' : (M.spatial f).I = fun j => still (J j) l') :
    (push hJ hz hτ hM).spatial f = push hJ hz (hτ.comp_map f) hM' :=
  PBordSimplex.ext rfl (Set.ext fun x =>
    (mem_change_only (h := isChange_push hJ hz hτ hM) (x := Total.map f x)).trans
      (mem_change_only (h := isChange_push hJ hz (hτ.comp_map f) hM')).symm)

/-- On the way the families stay unchanged along their intervals. -/
theorem IsProduct.push (hMi : IsProduct i M) : IsProduct i (push hJ hz hτ hM) := by
  intro a x hx t hxa ht
  have e : ∀ y ∈ Ioo ((M.I i).a a x.2.2) ((M.I i).b a x.2.2),
      only i (pushed hz τ) i y x.2.2 ∈ Ioo ((M.I i).a a x.2.2) ((M.I i).b a x.2.2) := fun y hy => by
    rw [only, Function.update_self]
    simp only [hM, still_a, still_b] at hy ⊢
    exact pushed_mem hJ hz hy x.2.2
  exact update_mem_change hx ⟨((M.I i).a_mono _ _ (Fin.zero_le _) _).trans_lt ht.1,
    ht.2.trans_le ((M.I i).b_mono _ _ (Fin.le_last _) _)⟩ (hMi a _ hx.2 _ (e _ hxa) (e t ht))

include hc in
/-- On the way the objects do not change. -/
theorem reindex_push (hMi : IsProduct i M) : (push hJ hz hτ hM).reindex c = M.reindex c := by
  refine PBordSimplex.ext rfl (Set.ext fun x => and_congr_left fun hx => ?_)
  have hx' : x.2 ∈ boxFamily fun j => (M.I j).reindex (c j) := hx
  rw [hM] at hx'
  have hx' := (hc.mem_boxFamily.1 hx').1
  refine mem_change_only.trans ?_
  rw [hMi.update_mem_iff hM hx' (pushed_mem hJ hz hx' _)]
  exact and_iff_right_of_imp fun h => M.subset_box x h

include hc in
/-- The transport of a family to the place where it is, is the end of the way. -/
theorem mem_carrySet_self (hk : k i ≠ 0) {α : Fin (l + 1) → Fin (m + 1)}
    {N : PBordSimplex r n d k₀ m} (h : M.reindex c = N.spatial α) {x : Total r d l} :
    x ∈ carrySet hz α α N.M M.M ↔ x ∈ (push hJ hz (ExtSimplex.isSmooth_const 1) hM).M := by
  refine Iff.trans ?_ mem_change_only.symm
  simp only [hM, mem_boxFamily_still i, pushed, Real.smoothTransition.one, sub_self, zero_mul,
    zero_add, one_mul]
  have key : (∀ j ≠ i, x.2.1 j ∈ Ioo ((J j).a 0 pt) ((J j).b (Fin.last _) pt)) →
      x.2.1 i ∈ Ioo ((J i).a 0 pt) z₁ → ((x.1, Function.update x.2.1 i (stepHeight (J i) 0),
        between α α (time (J i) z₀ (x.2.1 i)) x.2.2) ∈ N.M ↔
          (x.1, Function.update x.2.1 i (climb hz (x.2.1 i)), x.2.2) ∈ M.M) := fun hx hxi => by
    rw [between_self, climb_eq hJ hz hxi.1.le (.inr ⟨rfl, hxi.2.le⟩)]
    exact (mem_iff_of_reindex hc hM h hx (stepHeight_mem _ 0)).symm
  constructor
  · rintro ⟨hx, ⟨hxi, h⟩ | ⟨hxi, h⟩⟩
    · exact ⟨⟨⟨hxi.1, hxi.2.trans (hz.lt_right hk)⟩, hx⟩, (key hx hxi).1 h⟩
    · exact ⟨⟨⟨hz.lt_left.trans hxi.1, hxi.2⟩, hx⟩, h⟩
  · rintro ⟨⟨hxi, hx⟩, h⟩
    rcases lt_or_ge (x.2.1 i) z₁ with h' | h'
    · exact ⟨hx, .inl ⟨⟨hxi.1, h'⟩, (key hx ⟨hxi.1, h'⟩).2 h⟩⟩
    · exact ⟨hx, .inr ⟨⟨hz.2.1.trans_le h', hxi.2⟩, h⟩⟩

end Push

/-! ### The families over a simplex of objects -/

/-- The map of vertices of a simplex of `Δ[m]`. -/
def vertexMap {L : SimplexCategoryᵒᵖ} (α : (Δ[m] : SSet.{0}).obj L) :
    Fin (L.unop.len + 1) → Fin (m + 1) :=
  (SSet.stdSimplex.objEquiv α).toOrderHom

/-- **The families of bordisms over a simplex of objects are locally constant**: the families with
the objects at a vertex include into the families with the objects anywhere on the simplex by a weak
homotopy equivalence. -/
theorem isWeakEquivalence_fibre_standard {K₁ K₀ : (Fin d → SimplexCategory)ᵒᵖ} (g : K₁ ⟶ K₀)
    {i : Fin d} (_ : (K₀.unop i).len = 0) (h₁ : (K₁.unop i).len = 1)
    (hi : ∀ x, ((g.unop i).toOrderHom x : ℕ) = 0)
    (hj : ∀ j, j ≠ i → (K₀.unop j).len = (K₁.unop j).len ∧
      ∀ x, ((g.unop j).toOrderHom x : ℕ) = x)
    (J : ∀ j, IntSimplex (K₁.unop j).len 0) (hJ : IsSeparated (J i))
    (q : (standard r n i K₁ J : SSet.{0}) ⟶
      (standard r n i K₀ fun j => (J j).reindex (g.unop j).toOrderHom : SSet.{0}))
    (hq : q ≫ (standard r n i K₀ _).ι = (standard r n i K₁ J).ι ≫ (PBordV r n d).map g)
    ⦃m : ℕ⦄ (b : Δ[m] ⟶ (standard r n i K₀ fun j => (J j).reindex (g.unop j).toOrderHom : SSet.{0}))
    (v : Δ[0] ⟶ Δ[m]) ⦃F T : SSet.{0}⦄ ⦃t : T ⟶ (standard r n i K₁ J : SSet.{0})⦄ ⦃ρ : T ⟶ Δ[m]⦄
    ⦃k : F ⟶ T⦄ ⦃s : F ⟶ Δ[0]⦄ (sq : IsPullback t ρ q b) (sq' : IsPullback k s ρ v) :
    IsWeakEquivalence k := by
  have hc : IsFirst i fun j => (g.unop j).toOrderHom := ⟨fun x => Fin.ext (hi x),
    fun j hji y => ⟨⟨y, y.2.trans_eq (congrArg (· + 1) (hj j hji).1.symm)⟩,
      Fin.ext ((hj j hji).2 _)⟩⟩
  have hk : (K₁.unop i).len ≠ 0 := h₁.trans_ne one_ne_zero
  obtain ⟨z₀, z₁, hz⟩ := exists_isCollar hJ
  -- the family of objects
  let N : PBordSimplex r n d (fun j => (K₀.unop j).len) m :=
    (b.app (op ⦋m⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋m⦌))).1
  have hN : N.I = (fun j => still ((J j).reindex (g.unop j).toOrderHom) m) ∧ IsProduct i N :=
    (b.app (op ⦋m⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋m⦌))).2
  have hb : ∀ {L} (α : (Δ[m] : SSet.{0}).obj L), (b.app L α).1 = N.spatial (vertexMap α) :=
    fun {L} α => by
      have e : α = (Δ[m] : SSet.{0}).map (SSet.stdSimplex.objEquiv α).op
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋m⦌)) :=
        SSet.stdSimplex.objEquiv.injective (Category.comp_id _).symm
      exact congrArg Subtype.val ((congrArg (b.app L) e).trans
        (NatTrans.naturality_apply b (SSet.stdSimplex.objEquiv α).op _))
  have hq : ∀ {L} (y : (standard r n i K₁ J : SSet.{0}).obj L),
      (q.app L y).1 = y.1.reindex fun j => (g.unop j).toOrderHom := fun {L} y =>
    congrArg (fun f : (standard r n i K₁ J : SSet.{0}) ⟶ _ => f.app L y) hq
  have ht : ∀ {L} (z : T.obj L), (t.app L z).1.reindex (fun j => (g.unop j).toOrderHom) =
      N.spatial (vertexMap (ρ.app L z)) := fun {L} z => (hq _).symm.trans
    ((congrArg Subtype.val (congrArg (fun f : T ⟶ (standard r n i K₀ _ : SSet.{0}) => f.app L z)
      sq.w)).trans (hb _))
  have hM : ∀ {L} (z : T.obj L), (t.app L z).1.I = fun j => still (J j) L.unop.len := fun z =>
    (t.app _ z).2.1
  -- the transport
  have hcarry := fun (L : SimplexCategoryᵒᵖ) (z : (Δ[m] ⊗ T : SSet.{0}).obj L) =>
    exists_carry hc hJ hz hk (vertexMap z.1) (vertexMap (ρ.app L z.2)) hN.1 (hM z.2) (ht z.2)
  choose C hCI hCM using hcarry
  let τ₁ : Δ[m] ⊗ T ⟶ (standard r n i K₁ J : SSet.{0}) :=
    { app := fun L => TypeCat.ofHom fun z =>
        ⟨C L z, hCI L z, isProduct_carry hJ hz (hCI L z) (hCM L z)⟩
      naturality := fun L L' f => by
        ext z : 3
        refine Subtype.ext (PBordSimplex.ext ((hCI L' _).trans ?_) ((hCM L' _).trans ?_))
        · refine funext fun j => ?_
          change _ = ((C L z).I j).spatial _
          rw [hCI, ← IntSimplex.spatial_comp]
          rfl
        · have h₁ : ρ.app L' (T.map f z.2) = Δ[m].map f (ρ.app L z.2) :=
            NatTrans.naturality_apply ρ f z.2
          have h₂ : (t.app L' (T.map f z.2)).1 = (t.app L z.2).1.spatial f.unop.toOrderHom :=
            congrArg Subtype.val (NatTrans.naturality_apply t f z.2)
          change carrySet hz _ (vertexMap (ρ.app L' (T.map f z.2))) N.M
            (t.app L' (T.map f z.2)).1.M = Total.map f.unop.toOrderHom ⁻¹' (C L z).M
          rw [h₁, h₂, hCM, preimage_carrySet]
          rfl }
  have hτ₁ : τ₁ ≫ q = fst _ _ ≫ b := by
    ext L z
    exact Subtype.ext ((hq _).trans
      ((reindex_carry hc hz hN.1 hN.2 (hCI L z) (hCM L z)).trans (hb _).symm))
  -- the way from a family to its transport
  obtain ⟨H, h₀, h₁, hH⟩ := exists_homotopy_of_smooth (A := T)
    (B := (standard r n i K₁ J : SSet.{0})) (f := t) (g := lift ρ (𝟙 T) ≫ τ₁)
    (fun {L} z τ hτ => ⟨push hJ hz hτ (hM z), hM z, (t.app L z).2.2.push hJ hz hτ (hM z)⟩)
    (fun {L L'} θ z τ hτ => by
      have e : (t.app L' (T.map θ z)).1 = (t.app L z).1.spatial θ.unop.toOrderHom :=
        congrArg Subtype.val (NatTrans.naturality_apply t θ z)
      refine Subtype.ext ((spatial_push hJ hz hτ (hM z) θ.unop.toOrderHom (e ▸ hM _)).trans ?_)
      simp only [e])
    (fun z => Subtype.ext (push_zero hJ hz (hM z)))
    (fun {L} z => Subtype.ext (PBordSimplex.ext ((hM z).trans (hCI L (ρ.app L z, z)).symm)
      (Set.ext fun x => (mem_carrySet_self hc hJ hz (hM z) hk (ht z)).symm.trans
        (Set.ext_iff.1 (hCM L (ρ.app L z, z)) x).symm)))
  have hH : H ≫ q = (fst _ _ ≫ ρ) ≫ b := by
    ext L z
    obtain ⟨τ, hτ, e⟩ := hH z
    refine Subtype.ext ((hq (H.app L z)).trans (Eq.trans ?_ (hb _).symm))
    rw [e]
    exact (reindex_push hc hJ hz hτ (hM z.1) (t.app L z.1).2.2).trans (ht z.1)
  refine isWeakEquivalence_of_transport (sq.lift τ₁ (fst _ _) hτ₁) (sq.lift_snd _ _ _)
    (sq.lift H (fst _ _ ≫ ρ) hH) (sq.lift_snd _ _ _) (sq.hom_ext ?_ ?_) (sq.hom_ext ?_ ?_) sq'
  · rw [Category.assoc, sq.lift_fst, Category.id_comp, h₀]
  · rw [Category.assoc, sq.lift_snd, SSet.ι₀_fst_assoc, Category.id_comp]
  · rw [Category.assoc, sq.lift_fst, Category.assoc, sq.lift_fst, h₁]
  · rw [Category.assoc, sq.lift_snd, SSet.ι₁_fst_assoc, Category.assoc, sq.lift_snd, lift_fst]

end AdditionalLemmas.PBordSegal
