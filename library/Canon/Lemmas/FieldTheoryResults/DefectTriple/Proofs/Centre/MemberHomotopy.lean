/-
Forgetting the members outside a set, on arrows out of one object.
-/
import Canon.Lemmas.InfinityCat.InitialExtension
import Canon.Lemmas.InfinityCat.ModuleUnit.NerveSquare
import Canon.Lemmas.InfinityCat.SectionKan.FreeFamily
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.MemberForget
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Proofs.Centre.MemberIndex
import Canon.Lemmas.InfinityCat.AltSliceLeftFibration

/-!
# Forgetting members along inert edges

Let inert maps of pointed sets lift to coCartesian edges out of each object.  On the fine arrows
out of an object that use only the members in a set `S` there is a homotopy from the identity,
along lifts of the forgetting of the members outside `A`, into those that use only `S ∩ A`, which
is constant on these (compare Lurie, *Higher algebra*, Lemma 3.1.3.4).

## Main results

* `FieldTheoryResults.DefectTriple.MemberHomotopy.exists_memberHomotopy`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat

noncomputable section

namespace FieldTheoryResults.DefectTriple.MemberHomotopy

open ArrowLabels MemberIndex MemberForget

/-- A property of maps out of an object is one of their chains. -/
theorem arrow_rec {C : Type u} [Category.{0} C] {a b b' : C} (P : ∀ {c : C}, (a ⟶ c) → Prop)
    {f : a ⟶ b} {g : a ⟶ b'} (h : ComposableArrows.mk₁ f = ComposableArrows.mk₁ g) (hf : P f) :
    P g := by
  obtain rfl : b = b' := congrArg (fun w : ComposableArrows C 1 => w.obj 1) h
  obtain rfl : f = g :=
    eq_of_heq (congr_arg_heq (fun w : ComposableArrows C 1 => ComposableArrows.hom w) h)
  exact hf

/-- On chains of objects where a transformation is an identification its homotopy is constant. -/
theorem whiskerRight_nerveHomotopy_eq_fst {J C : Type u} [Category.{0} J] [Category.{0} C]
    {F G : J ⥤ C} (α : F ⟶ G) (P : ObjectProperty J)
    (hP : ∀ X, P X → ∃ e : F.obj X = G.obj X, α.app X = eqToHom e) {Z : SSet.{u}}
    (j : Z ⟶ nerve J) (hj : ∀ z : Z _⦋0⦌, P (nerveEquiv (j.app _ z))) :
    j ▷ Δ[1] ≫ nerveHomotopy α = fst _ _ ≫ j ≫ nerveMap F := by
  have hle : Subcomplex.range j ≤ Subcomplex.range (nerveMap P.ι) := by
    rintro d _ ⟨z, rfl⟩
    refine (mem_range_nerveMap_ι P _).2 fun i => ?_
    exact (congrArg P (congrArg nerveEquiv (NatTrans.naturality_apply j
      (SimplexCategory.const ⦋0⦌ d.unop i).op z))).mp (hj _)
  have := mono_nerveMap_ι P
  let j' : Z ⟶ nerve P.FullSubcategory :=
    Subcomplex.lift j hle ≫ inv (Subcomplex.toRange (nerveMap P.ι))
  have hj' : j' ≫ nerveMap P.ι = j := by
    have e : inv (Subcomplex.toRange (nerveMap P.ι)) ≫ nerveMap P.ι =
        (Subcomplex.range (nerveMap P.ι)).ι :=
      (IsIso.inv_comp_eq _).2 (Subcomplex.toRange_ι _).symm
    rw [Category.assoc, e, Subcomplex.lift_ι]
  have he : ∀ X : P.FullSubcategory, F.obj X.obj = G.obj X.obj := fun X => (hP _ X.property).1
  have happ : ∀ X : P.FullSubcategory, α.app X.obj = eqToHom (he X) :=
    fun X => (hP _ X.property).2
  have hFG : P.ι ⋙ F = P.ι ⋙ G := by
    refine CategoryTheory.Functor.ext he fun X Y f => ?_
    have h := α.naturality (P.ι.map f)
    rw [show α.app (P.ι.obj X) = _ from happ X, show α.app (P.ι.obj Y) = _ from happ Y] at h
    change F.map (P.ι.map f) = eqToHom _ ≫ G.map (P.ι.map f) ≫ eqToHom _
    rw [← reassoc_of% h, eqToHom_trans, eqToHom_refl, Category.comp_id]
  rw [← hj', comp_whiskerRight_assoc, nerveMap_whiskerRight_nerveHomotopy,
    SectionKan.nerveHomotopy_of_app_eq hFG (Functor.whiskerLeft P.ι α) happ]
  exact whiskerRight_fst_assoc _ _ _

variable {D : SSet.{u}} [Quasicategory D] (t : D ⟶ NFin.{u})
  {σ : (Δ[0] : SSet.{u}) ⟶ D}

omit [Quasicategory D] in
/-- The vertices of the part of the fine arrows that use only some members. -/
theorem mem_fineUsing_vertex_iff {S : Set ℕ} (c : (Squares.cells (𝟙 D) σ) _⦋0⦌) :
    c ∈ (fineUsing t σ S).obj (op ⦋0⦌) ↔ IsFine t c ∧ UsesOnly t S c := by
  have hc : ∀ i : Fin 1, (Squares.cells (𝟙 D) σ).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ i).op c = c :=
    fun i => (congrArg (fun φ : ⦋0⦌ ⟶ ⦋0⦌ => (Squares.cells (𝟙 D) σ).map φ.op c)
      (Subsingleton.elim _ (𝟙 ⦋0⦌))).trans
      (ConcreteCategory.congr_hom ((Squares.cells (𝟙 D) σ).map_id (op ⦋0⦌)) c)
  exact ⟨fun h => (congrArg (fun d => IsFine t d ∧ UsesOnly t S d) (hc 0)).mp (h 0),
    fun h i => (congrArg (fun d => IsFine t d ∧ UsesOnly t S d) (hc i)).mpr h⟩

variable [InnerFibration t]

/-- **Forgetting members along inert edges**, constant where nothing is forgotten. -/
theorem exists_memberHomotopy
    (hlift : ∀ (x : D _⦋0⦌) (f : NFin.{u} _⦋1⦌), NFin.δ 1 f = t.app _ x → NFin.IsInertEdge f →
      ∃ e : D _⦋1⦌, D.δ 1 e = x ∧ t.app _ e = f ∧ IsCoCartesianEdge t e)
    (A S : Set ℕ) :
    ∃ H : (fineUsing t σ S : SSet.{u}) ⊗ Δ[1] ⟶ (fineUsing t σ S : SSet.{u}),
      ι₀ ≫ H = 𝟙 _ ∧
      ((fineUsing t σ A).preimage (fineUsing t σ S).ι).ι ▷ Δ[1] ≫ H =
        fst _ _ ≫ ((fineUsing t σ A).preimage (fineUsing t σ S).ι).ι ∧
      (∀ x : (fineUsing t σ S : SSet.{u}) _⦋0⦌,
        IsCoCartesianEdge t ((altSlice.forget (σ ≫ 𝟙 D)).app _
          (componentEdge H rfl rfl x).edge.1)) ∧
      (∀ x : (fineUsing t σ S : SSet.{u}) _⦋0⦌,
        ((ι₁ ≫ H).app (op ⦋0⦌) x).1 ∈ (fineUsing t σ (S ∩ A)).obj (op ⦋0⦌)) ∧
      ∀ (j : (fineUsing t σ S : SSet.{u}) ⟶ nerve (StructuredArrow (source t σ) (𝟭 FinPtd.{u}))),
        IsIndexLift t σ (fineUsing t σ S).ι j → ∀ x : (fineUsing t σ S : SSet.{u}) _⦋0⦌,
          ∃ f : objectAt j x ⟶ objectAt ((ι₁ ≫ H) ≫ j) x,
            FinPtd.IsInert f.right ∧ (∀ z, f.right z = none ↔ z ∉ keep A (objectAt j x)) ∧
            t.app _ ((altSlice.forget (σ ≫ 𝟙 D)).app _ (componentEdge H rfl rfl x).edge.1) =
              ComposableArrows.mk₁ f.right := by
  let Y := fineUsing t σ S
  let π : (Y : SSet.{u}) ⟶ D := Y.ι ≫ altSlice.forget (σ ≫ 𝟙 D)
  let J := StructuredArrow (source t σ) (𝟭 FinPtd.{u})
  obtain ⟨j, hj⟩ := exists_lift_index t σ Y.ι
  let v : (Y : SSet.{u}) ⊗ Δ[1] ⟶ NFin.{u} := j ▷ Δ[1] ≫ nerveHomotopy (toForget A)
  let P : (Y : SSet.{u}).Subcomplex := (fineUsing t σ A).preimage Y.ι
  have hfine : ∀ x : (Y : SSet.{u}) _⦋0⦌, IsFine t x.1 ∧ UsesOnly t S x.1 := fun x =>
    (mem_fineUsing_vertex_iff t x.1).1 x.2
  have hkeep : ∀ x : (P : SSet.{u}) _⦋0⦌, keep A (objectAt (P.ι ≫ j) x) = Finset.univ := by
    intro x
    exact keep_eq_univ ((usesOnly_iff hj x.1 A).1 ((mem_fineUsing_vertex_iff t x.1.1).1 x.2).2)
  have hstat : P.ι ▷ Δ[1] ≫ v = fst _ _ ≫ (P.ι ≫ j) ≫ nerveMap (StructuredArrow.proj _ _) := by
    refine (comp_whiskerRight_assoc _ _ _ _).symm.trans ?_
    exact whiskerRight_nerveHomotopy_eq_fst (toForget A)
      (fun X : J => keep A X = Finset.univ) (fun X h => toKept_eq_eqToHom h) _ hkeep
  have hj₀ : ι₀ ≫ v = j ≫ nerveMap (StructuredArrow.proj _ _) :=
    (ι₀_comp_assoc _ _).trans (congrArg (j ≫ ·) (ι₀_nerveHomotopy (toForget A)))
  have hv₀ : π ≫ t = ι₀ ≫ v := (Category.assoc _ _ _).trans (hj₀.trans hj.1).symm
  have hcomp : ∀ b : (Y : SSet.{u}) _⦋0⦌,
      SSet.yonedaEquiv (lift (SSet.const b) (𝟙 Δ[1]) ≫ v) =
        ComposableArrows.mk₁ (toKept A (objectAt j b)) := fun b => by
    refine (congrArg SSet.yonedaEquiv ((lift_whiskerRight_assoc _ _ _ _).trans
      (congrArg (fun a => lift a (𝟙 Δ[1]) ≫ nerveHomotopy (toForget A))
        ((const_comp b j).trans (congrArg SSet.const
          (nerveEquiv.symm_apply_apply _).symm))))).trans ?_
    exact component_nerveHomotopy (toForget A) _
  obtain ⟨H₀, hH₀P, hH₀₀, hH₀t, hH₀c⟩ := exists_coCartesian_homotopy_extension (p := t) P
    (fst _ _ ≫ P.ι ≫ π) π v (by rw [ι₀_fst_assoc])
    (by
      rw [hstat, Category.assoc, Category.assoc, hv₀, hj₀]
      exact rfl)
    hv₀
    (fun k => by
      rw [lift_fst_assoc, const_comp]
      refine (congrArg (IsCoCartesianEdge t) ((congrArg SSet.yonedaEquiv (Category.id_comp _)).symm.trans
        ((SSet.yonedaEquiv_comp (𝟙 (Δ[1] : SSet.{u})) _).trans (const_app_one _ _)))).mpr ?_
      exact isCoCartesianEdge_σ inferInstance _)
    (fun b _ => hlift (π.app _ b) _ (by
      rw [δ_one_component, ← hv₀]
      rfl) (by
      rw [hcomp]
      exact isInert_toKept _))
  have hπ : leftFibrations (altSlice.forget (σ ≫ 𝟙 D)) := altSlice.leftFibrations_forget _
  obtain ⟨H₁, hH₁π, hH₁P, hH₁₀⟩ := hπ.exists_homotopy_lift P.ι H₀ (fst _ _ ≫ P.ι ≫ Y.ι) Y.ι
    (by rw [hH₀P]; simp only [Category.assoc]; rfl)
    (by rw [hH₀₀]) (by rw [ι₀_fst_assoc])
  -- the indices along the homotopy
  have key : ∀ (k : (Y : SSet.{u}) ⊗ Δ[1] ⟶ nerve J), IsIndexLift t σ H₁ k → ι₀ ≫ k = j →
      ∀ x : (Y : SSet.{u}) _⦋0⦌, ∃ f : objectAt j x ⟶ objectAt (ι₁ ≫ k) x,
        FinPtd.IsInert f.right ∧ (∀ z, f.right z = none ↔ z ∉ keep A (objectAt j x)) ∧
          t.app _ ((altSlice.forget (σ ≫ 𝟙 D)).app _ (componentEdge H₁ rfl rfl x).edge) =
            ComposableArrows.mk₁ f.right := by
    intro k hk hk₀ x
    let e := componentEdge k hk₀ rfl x
    have he : ComposableArrows.mk₁ (nerve.homEquiv e).right =
        ComposableArrows.mk₁ (toKept A (objectAt j x)) := by
      have h₁ : (nerveMap (StructuredArrow.proj (source t σ) (𝟭 FinPtd.{u}))).app _ e.edge =
          ComposableArrows.mk₁ (nerve.homEquiv e).right :=
        (congrArg (fun w => (nerveMap _).app _ w)
          ((nerve.mk₁_homEquiv_apply e).trans (ComposableArrows.mk₁_hom _)).symm).trans
          (nerveMap_app_mk₁ _ _)
      have h₂ : k ≫ nerveMap (StructuredArrow.proj (source t σ) (𝟭 FinPtd.{u})) = v := by
        rw [hk.1, reassoc_of% hH₁π, hH₀t]
      refine h₁.symm.trans ((congrArg (fun w => (nerveMap _).app _ w)
        ((component_eq_app_σ k x).symm : e.edge = _)).trans ?_)
      exact (congrArg (fun w => SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ w)) h₂).trans
        (hcomp x)
    let Q : ∀ {c : FinPtd.{u}}, ((objectAt j x).right ⟶ c) → Prop := fun {_} g =>
      FinPtd.IsInert g ∧ ∀ z, g z = none ↔ z ∉ keep A (objectAt j x)
    obtain ⟨hi, hn⟩ := arrow_rec @Q he.symm
      ⟨isInert_toKept (A := A) _, fun _ => toKept_eq_none_iff⟩
    refine ⟨nerve.homEquiv e, hi, hn, ?_⟩
    rw [he, ← hcomp, ← hH₀t, ← hH₁π]
    exact (component_eq_app_σ ((H₁ ≫ altSlice.forget (σ ≫ 𝟙 D)) ≫ t) x).symm
  -- its end uses only the members in `A`
  obtain ⟨k₁, hk₁⟩ := exists_lift_index t σ H₁
  have hk₁₀ : ι₀ ≫ k₁ = j := by
    have h := hk₁.comp ι₀
    rw [hH₁₀] at h
    exact h.hom_ext hj
  have hk₁₁ : IsIndexLift t σ (ι₁ ≫ H₁) (ι₁ ≫ k₁) := hk₁.comp ι₁
  have hend : ∀ x : (Y : SSet.{u}) _⦋0⦌,
      (ι₁ ≫ H₁).app _ x ∈ (fineUsing t σ (S ∩ A)).obj (op ⦋0⦌) := by
    intro x
    obtain ⟨f, hi, hn, -⟩ := key k₁ hk₁ hk₁₀ x
    have hw : ∀ i, (objectAt (ι₁ ≫ k₁) x).hom i = ((objectAt j x).hom i).bind f.right :=
      fun i => (congrFun (StructuredArrow.w f) i).symm
    refine (mem_fineUsing_vertex_iff t _).2 ⟨(isFine_iff hk₁₁ x).2 fun i i' hii hi' => ?_,
      (usesOnly_iff hk₁₁ x _).2 fun i hnS => ?_⟩
    · rw [hw, hw] at hii
      rw [hw] at hi'
      cases hz : (objectAt j x).hom i with
      | none => exact absurd (by rw [hz]; rfl) hi'
      | some z =>
        rw [hz, Option.bind_some] at hii hi'
        obtain ⟨w, hzw⟩ := Option.ne_none_iff_exists'.1 hi'
        obtain ⟨z', hz', hz'w⟩ := Option.bind_eq_some_iff.1 (hii.symm.trans hzw)
        obtain rfl : z = z' := (hi w).unique hzw hz'w
        exact (isFine_iff hj x).1 (hfine x).1 i i' (hz.trans hz'.symm) (by simp [hz])
    · rw [hw]
      cases hz : (objectAt j x).hom i with
      | none => rfl
      | some z =>
        refine (Option.bind_some _ _).trans ((hn z).2 fun hk => ?_)
        refine hnS ⟨?_, ?_⟩
        · by_contra hS
          exact absurd (((usesOnly_iff hj x S).1 (hfine x).2 i hS).symm.trans hz) nofun
        · by_contra hA
          exact MemberForget.mem_keep.1 hk i hA hz
  have hle : Subcomplex.range H₁ ≤ Y := by
    rintro d _ ⟨z, rfl⟩ i
    rw [← NatTrans.naturality_apply H₁]
    generalize ((Y : SSet.{u}) ⊗ Δ[1]).map (SimplexCategory.const ⦋0⦌ d.unop i).op z = v'
    obtain ⟨x, s⟩ := v'
    obtain ⟨ε, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective s
    fin_cases ε
    · exact (congrArg (fun c => IsFine t c ∧ UsesOnly t S c)
        (ConcreteCategory.congr_hom (NatTrans.congr_app hH₁₀ (op ⦋0⦌)) x :)).mpr (hfine x)
    · exact ((mem_fineUsing_vertex_iff t _).1 (hend x)).imp id fun h =>
        h.mono Set.inter_subset_left
  refine ⟨Subcomplex.lift H₁ hle, ?_, ?_, fun x => ?_, fun x => hend x, fun j' hj' x => ?_⟩
  · rw [← cancel_mono Y.ι, Category.assoc, Subcomplex.lift_ι, hH₁₀, Category.id_comp]
  · rw [← cancel_mono Y.ι, Category.assoc, Subcomplex.lift_ι, hH₁P]
    rfl
  · refine (congrArg (IsCoCartesianEdge t) ?_).mp (hH₀c x)
    rw [← hH₁π]
    exact component_eq_app_σ (H₁ ≫ altSlice.forget (σ ≫ 𝟙 D)) x
  · obtain rfl := hj'.hom_ext hj
    have hk' : ι₁ ≫ k₁ = (ι₁ ≫ Subcomplex.lift H₁ hle) ≫ j' := by
      refine hk₁₁.hom_ext ?_
      have h := hj'.comp (ι₁ ≫ Subcomplex.lift H₁ hle)
      rwa [Category.assoc, Subcomplex.lift_ι] at h
    have h := key k₁ hk₁ hk₁₀ x
    rw [hk'] at h
    exact h

end FieldTheoryResults.DefectTriple.MemberHomotopy

end
