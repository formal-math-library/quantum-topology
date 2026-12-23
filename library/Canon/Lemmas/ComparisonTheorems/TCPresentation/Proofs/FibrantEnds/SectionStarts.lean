import Canon.Lemmas.ComparisonTheorems.TCPresentation.ChainRows.Invertible
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.FibrantEnds.Levels
import Canon.Lemmas.InfinityCat.CoreEdges
import Canon.Lemmas.FurtherNotions.ModuleUnit.SectionEquivalences

/-!
# The starts of chains of 2-cells between sections
-/

universe w v u

open CategoryTheory Simplicial MonoidalCategory Opposite Published2.DuskinNerve InfinityCat
open HigherCat HigherCat.Bridge
open CartesianMonoidalCategory (fst snd lift)
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

noncomputable section

namespace ComparisonTheorems.TCPresentation

/-- An edge of a family of two variables lies in a set closed under composition when its two
components do. -/
theorem app_mem_of_components {K L X : SSet.{u}} (H : K ⊗ L ⟶ X) {P : Set (X _⦋1⦌)}
    (hP : ∀ t : X _⦋2⦌, X.δ 2 t ∈ P → X.δ 0 t ∈ P → X.δ 1 t ∈ P) (d : K _⦋1⦌) (e : L _⦋1⦌)
    (h₁ : H.app _ (d, L.σ 0 (L.δ 1 e)) ∈ P) (h₀ : H.app _ (K.σ 0 (K.δ 0 d), e) ∈ P) :
    H.app _ (d, e) ∈ P := by
  have h : ∀ (i : Fin 3) (a : K _⦋1⦌) (b : L _⦋1⦌), K.δ i (K.σ 1 d) = a → L.δ i (L.σ 0 e) = b →
      X.δ i (H.app (op ⦋2⦌) (K.σ 1 d, L.σ 0 e)) = H.app _ (a, b) := by
    rintro i _ _ rfl rfl
    exact (NatTrans.naturality_apply H (SimplexCategory.δ i).op _).symm
  have h₂ := h 2 d (L.σ 0 (L.δ 1 e)) (K.δ_comp_σ_succ_apply (i := 1) d)
    (SSet.δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) e)
  have h₀' := h 0 (K.σ 0 (K.δ 0 d)) e (SSet.δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl d)
    (L.δ_comp_σ_self_apply (i := 0) e)
  rw [← h 1 d e (K.δ_comp_σ_self_apply (i := 1) d) (L.δ_comp_σ_succ_apply (i := 0) e)]
  exact hP _ (h₂ ▸ h₁) (h₀' ▸ h₀)

/-- Equivalences of maps have equivalences as values at the vertices. -/
theorem isInvertibleEdge_uncurry_core {D V X : SSet.{u}} [Quasicategory V]
    {S : ((ihom D).obj V).Subcomplex} (f : X ⟶ (core (S : SSet.{u}) : SSet.{u})) (k : D _⦋0⦌)
    (e : X _⦋1⦌) : V.IsInvertibleEdge
      ((MonoidalClosed.uncurry (f ≫ (core _).ι ≫ S.ι)).app _ (D.σ 0 k, e)) := by
  refine (congrArg V.IsInvertibleEdge ?_).mp
    (isInvertibleEdge_app_core (S.ι ≫ Canon.evalVertex k V) (f.app _ e))
  refine (congrArg (fun t : X ⟶ V => t.app _ e)
    (Canon.comp_evalVertex (f ≫ (core _).ι ≫ S.ι) k)).trans ?_
  exact congrArg (fun g => (MonoidalClosed.uncurry (f ≫ (core _).ι ≫ S.ι)).app _
    (D.map (Quiver.Hom.op g) k, e)) (Subsingleton.elim _ (SimplexCategory.σ 0))

/-- Products keep monomorphisms. -/
theorem mono_whiskerLeft (D : SSet.{u}) {X X' : SSet.{u}} (f : X ⟶ X') [Mono f] : Mono (D ◁ f) :=
  ⟨fun a b e => CartesianMonoidalCategory.hom_ext _ _ (by simpa using e =≫ fst _ _)
    ((cancel_mono f).1 (by simpa using e =≫ snd _ _))⟩

variable {B : Type u} [Bicategory.{w, v} B]

/-- Constant chains are chains of isomorphisms. -/
theorem chainNerve_map_const_mem (q : ℕ) (e : ((chainNerve B).obj (op ⦋0⦌)) _⦋1⦌) :
    ((chainNerve B).map (SimplexCategory.const ⦋q⦌ ⦋0⦌ 0).op).app _ e ∈ invertibleEdges B q := by
  obtain ⟨x, hx⟩ := exists_cellVertex_eq ((duskinNerve (Chains B ⦋0⦌)).δ 1 e)
  obtain ⟨y, hy⟩ := exists_cellVertex_eq ((duskinNerve (Chains B ⦋0⦌)).δ 0 e)
  obtain ⟨F, rfl⟩ := exists_cellEdge_eq hx.symm hy.symm
  rw [chainNerve_map_cellEdge]
  exact cellEdge_mem_invertibleEdges.2 fun i j f => inferInstanceAs (IsIso (F.map (𝟙 _)))

variable (B) in
/-- The part of a row with the chains of invertible 2-cells as morphisms. -/
abbrev invertiblePart (l : Fin 1 → SimplexCategory) : ((rows B).obj (op l)).Subcomplex :=
  invertibleRow B (l 0).len

/-- The start of the chains of a row. -/
abbrev fromZero {m : ℕ} (l : Fin m → SimplexCategory) : zeroIndex m ⟶ l :=
  fun i => SimplexCategory.const ⦋0⦌ (l i) 0

/-- The start, on the chains of invertible 2-cells of a row, is a trivial fibration. -/
theorem rlp_invertiblePart (l : Fin 1 → SimplexCategory) :
    (MorphismProperty.monomorphisms SSet.{max u v w}).rlp
      ((invertiblePart B l).ι ≫ (rows B).map (fromZero l).op) :=
  rlp_start B (l 0).len

/-- The rows of a bicategory are infinity-categories. -/
theorem quasicategory_rows_obj (l) : Quasicategory ((rows B).obj l) :=
  inferInstanceAs (Quasicategory (duskinNerve (Chains B (l.unop 0))))

variable {l : Fin 1 → SimplexCategory} {D : SSet.{max u v w}}

/-- Equivalences between maps to a row which are constant chains are families of chains of
invertible 2-cells. -/
theorem range_uncurry_core_le {S : ((ihom D).obj ((rows B).obj (op l))).Subcomplex}
    (hS : ∀ x ∈ S.obj (op ⦋0⦌),
      x ∈ Set.range (((ihom D).map ((rows B).map (toZero l).op)).app (op ⦋0⦌)))
    {X : SSet.{max u v w}} (f : X ⟶ (core (S : SSet.{max u v w}) : SSet.{max u v w})) :
    Subcomplex.range (MonoidalClosed.uncurry (f ≫ (core _).ι ≫ S.ι)) ≤ invertiblePart B l := by
  refine range_le_edgeSubcomplex _ _ fun ⟨d, e⟩ =>
    app_mem_of_components _ comp_mem_invertibleEdges d e ?_ ?_
  · let v : Δ[0] ⟶ X := yonedaEquiv.symm (X.δ 1 e)
    obtain ⟨c, hc⟩ := hS _ (yonedaEquiv (v ≫ f ≫ (core _).ι)).2
    have hs : (yonedaEquiv.symm c : Δ[0] ⟶ _) ≫ (ihom D).map ((rows B).map (toZero l).op) =
        v ≫ f ≫ (core _).ι ≫ S.ι := by
      rw [yonedaEquiv_symm_comp, hc]
      exact (yonedaEquiv_symm_comp _ S.ι).symm.trans ((congrArg (· ≫ S.ι)
        (Equiv.symm_apply_apply yonedaEquiv (v ≫ f ≫ (core _).ι))).trans (by simp))
    have e₁ := congrArg MonoidalClosed.uncurry hs
    rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_natural_left] at e₁
    have e₂ := congrArg (fun t : D ⊗ Δ[0] ⟶ (rows B).obj (op l) =>
      t.app _ (d, (Δ[0] : SSet).σ 0 (yonedaEquiv (𝟙 _)))) e₁
    have e₃ : v.app _ ((Δ[0] : SSet).σ 0 (yonedaEquiv (𝟙 _))) = X.σ 0 (X.δ 1 e) :=
      (NatTrans.naturality_apply v (SimplexCategory.σ 0).op _).trans
        (congrArg (X.σ 0) (yonedaEquiv_symm_app_id _))
    exact (congrArg (· ∈ invertibleEdges B (l 0).len) (e₂.trans
      (congrArg (fun t => (MonoidalClosed.uncurry (f ≫ (core _).ι ≫ S.ι)).app _ (d, t))
        e₃))).mp (chainNerve_map_const_mem _ _)
  · have := quasicategory_rows_obj (B := B) (op l)
    exact mem_invertibleEdges_of_isInvertibleEdge (e := Edge.mk' _)
      ((isInvertibleEdge_iff_edge _).2 (isInvertibleEdge_uncurry_core f _ e))

/-- **Starts of families of chains of 2-cells.** Let the vertices of an infinity-category `S` of
sections of a row be constant chains, and let `S₀` consist of the starts of the chains in `S`.  Then
the equivalences of `S` are trivially fibred over those of `S₀`. -/
theorem rlp_coreMap_of_start {π : rows B ⟶ (Functor.const _).obj NFin.{max u v w}}
    [InnerFibration (π.app (op l) : (rows B).obj (op l) ⟶ NFin.{max u v w})] {u : D ⟶ NFin}
    {P : Set (((ihom D).obj ((rows B).obj (op l))) _⦋0⦌)}
    {P₀ : Set (((ihom D).obj ((rows B).obj (op (zeroIndex 1)))) _⦋0⦌)}
    (hP : ∀ x ∈ P, x ∈ Set.range (((ihom D).map ((rows B).map (toZero l).op)).app (op ⦋0⦌)))
    {s : (fullSections (π.app (op l) : (rows B).obj (op l) ⟶ NFin.{max u v w}) u P :
        SSet.{max u v w}) ⟶ (fullSections (π.app (op (zeroIndex 1)) :
          (rows B).obj (op (zeroIndex 1)) ⟶ NFin.{max u v w}) u P₀ : SSet.{max u v w})}
    (hs : s ≫ Subcomplex.ι _ = Subcomplex.ι _ ≫ (ihom D).map ((rows B).map (fromZero l).op))
    {d : (fullSections (π.app (op (zeroIndex 1)) :
          (rows B).obj (op (zeroIndex 1)) ⟶ NFin.{max u v w}) u P₀ : SSet.{max u v w}) ⟶
        (fullSections (π.app (op l) : (rows B).obj (op l) ⟶ NFin.{max u v w}) u P :
          SSet.{max u v w})}
    (hd : d ≫ Subcomplex.ι _ = Subcomplex.ι _ ≫ (ihom D).map ((rows B).map (toZero l).op)) :
    (MorphismProperty.monomorphisms SSet.{max u v w}).rlp (coreMap s) := by
  let S := fullSections (π.app (op l) : (rows B).obj (op l) ⟶ NFin.{max u v w}) u P
  let S₀ := fullSections (π.app (op (zeroIndex 1)) :
    (rows B).obj (op (zeroIndex 1)) ⟶ NFin.{max u v w}) u P₀
  have hs' : s ≫ S₀.ι = S.ι ≫ (ihom D).map ((rows B).map (fromZero l).op) := hs
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨_ | n⟩
  · have e : d ≫ s = 𝟙 _ := by
      rw [← cancel_mono S₀.ι, Category.assoc, hs, reassoc_of% hd, ← Functor.map_comp,
        ← Functor.map_comp, ← op_comp, show fromZero l ≫ toZero l = 𝟙 _ from
          funext fun _ => SimplexCategory.isTerminalZero.hom_ext _ _, op_id,
        CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id,
        Category.id_comp]
    refine ⟨fun {a b} sq => ⟨⟨b ≫ coreMap d, ?_, ?_⟩⟩⟩
    · ext
    · rw [Category.assoc, ← coreMap_comp, e, coreMap_id, Category.comp_id]
  · refine ⟨fun {a b} sq => ?_⟩
    have := quasicategory_rows_obj (B := B) (op l)
    let M := invertiblePart B l
    let A : D ⊗ (∂Δ[n + 1] : SSet.{max u v w}) ⟶ (M : SSet.{max u v w}) :=
      Subcomplex.lift _ (range_uncurry_core_le (S := S)
        (fun x hx => hP x ((vertex_mem_fullSubcomplex_iff _).1 hx.2)) a)
    have hA : A ≫ M.ι = MonoidalClosed.uncurry (a ≫ (core _).ι ≫ S.ι) := Subcomplex.lift_ι _ _
    let b' := MonoidalClosed.uncurry (b ≫ (core _).ι ≫ S₀.ι)
    have sq' : CommSq A (D ◁ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{max u v w}).Subcomplex).ι)
        (M.ι ≫ (rows B).map (fromZero l).op) b' := ⟨by
      rw [reassoc_of% hA, ← MonoidalClosed.uncurry_natural_left, ← reassoc_of% sq.w,
        coreMap_ι_assoc, hs, ← MonoidalClosed.uncurry_natural_right]
      simp only [Category.assoc]
      rfl⟩
    have := mono_whiskerLeft D (∂Δ[n + 1] : (Δ[n + 1] : SSet.{max u v w}).Subcomplex).ι
    have := rlp_invertiblePart (B := B) l _ (MorphismProperty.monomorphisms.infer_property
      (D ◁ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{max u v w}).Subcomplex).ι))
    have hπ : M.ι ≫ (π.app (op l) : (rows B).obj (op l) ⟶ NFin.{max u v w}) =
        (M.ι ≫ (rows B).map (fromZero l).op) ≫
          (π.app (op (zeroIndex 1)) : (rows B).obj (op (zeroIndex 1)) ⟶ NFin.{max u v w}) := by
      rw [Category.assoc]
      exact congrArg (M.ι ≫ ·) ((π.naturality (fromZero l).op).trans (Category.comp_id _)).symm
    let G := MonoidalClosed.curry (sq'.lift ≫ M.ι)
    have hG : (∂Δ[n + 1] : (Δ[n + 1] : SSet.{max u v w}).Subcomplex).ι ≫ G =
        a ≫ (core _).ι ≫ S.ι := by
      rw [← MonoidalClosed.curry_natural_left, sq'.fac_left_assoc, hA, MonoidalClosed.curry_uncurry]
    have hGr : Subcomplex.range G ≤ S := by
      refine le_inf (range_le_fibre _ _ _ ?_) (range_le_fullSubcomplex _ fun y => ?_)
      · rw [← MonoidalClosed.curry_natural_right, Category.assoc, hπ, sq'.fac_right_assoc,
          ← Monadicity.curry_fst_eq_const]
        exact congrArg MonoidalClosed.curry (uncurry_sections_comp (π := (π.app (op (zeroIndex 1)) :
          (rows B).obj (op (zeroIndex 1)) ⟶ NFin.{max u v w}))
            (b ≫ (core _).ι ≫ Subcomplex.homOfLE inf_le_left))
      · have hy : y ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{max u v w}).Subcomplex).obj (op ⦋0⦌) := by
          rw [SSet.boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]
          trivial
        rw [show G.app _ y = _ from congrArg (fun t => t.app (op ⦋0⦌) ⟨y, hy⟩) hG]
        exact (vertex_mem_fullSubcomplex_iff _).1 (a.app _ ⟨y, hy⟩).1.2.2
    let G' : (Δ[n + 1] : SSet.{max u v w}) ⟶ (S : SSet.{max u v w}) := Subcomplex.lift G hGr
    have hc : Subcomplex.range G' ≤ core _ := range_le_core_of_edges G' fun ε =>
      isInvertibleEdge_sections_inf_fullSubcomplex _ ((isInvertibleEdge_iff_edge _).2
        (isInvertibleEdge_of_components (Edge.mk' (G.app _ ε)) fun d => by
          have := quasicategory_rows_obj (B := B) (op (zeroIndex 1))
          have hm : IsEquivalenceEdge_o (Edge.mk' (sq'.lift.app _ (D.σ 0 d, ε))) :=
            isEquivalenceEdge_of_rlp (rlp_invertiblePart (B := B) l) (isEquivalenceEdge_of_edge_eq
              (e := Edge.mk' _) (congrArg (fun t => t.app (op ⦋1⦌) (D.σ 0 d, ε)) sq'.fac_right.symm)
              ((isInvertibleEdge_iff_isEquivalenceEdge _).1 ((isInvertibleEdge_iff_edge _).2
                (isInvertibleEdge_uncurry_core b d ε))))
          refine (congrArg (SSet.IsInvertibleEdge _) ?_).mp ((isInvertibleEdge_iff_edge _).1
            ((isInvertibleEdge_iff_isEquivalenceEdge _).2 (hm.map fun J => J.map M.ι)))
          refine Eq.trans ?_ (congrArg (fun t : Δ[n + 1] ⟶ (rows B).obj (op l) => t.app _ ε)
            (comp_evalAt G d)).symm
          rw [MonoidalClosed.uncurry_curry]
          exact congrArg (fun g => (sq'.lift ≫ M.ι).app _ (D.map (Quiver.Hom.op g) d, ε))
            (Subsingleton.elim (SimplexCategory.σ 0) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))))
    have hι : Subcomplex.lift G' hc ≫ (core _).ι ≫ S.ι = G := by
      rw [Subcomplex.lift_ι_assoc, Subcomplex.lift_ι]
    refine ⟨⟨⟨Subcomplex.lift G' hc, ?_, ?_⟩⟩⟩
    · rw [← cancel_mono (core _).ι, ← cancel_mono S.ι]
      simp only [Category.assoc]
      rw [hι, hG]
    · rw [← cancel_mono (core _).ι, ← cancel_mono S₀.ι]
      refine MonoidalClosed.uncurry_injective ?_
      simp only [Category.assoc, coreMap_ι_assoc]
      rw [hs', reassoc_of% hι, MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry,
        Category.assoc, sq'.fac_right]

end ComparisonTheorems.TCPresentation
