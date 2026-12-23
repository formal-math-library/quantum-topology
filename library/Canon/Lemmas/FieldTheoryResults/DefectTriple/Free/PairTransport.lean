/-
Restriction of functors of two variables to coreflective parts.
-/
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.SplitActions

/-!
# Restriction of sections to coreflective parts

When every object of a part of a category and of `E` has a chosen coCartesian arrow from a
smaller part, restriction to the smaller parts is an equivalence of the sections that keep
coCartesian edges, with no value prescribed (Lurie, *Higher algebra*, 2.2.4.9).

## Main results

* `FieldTheoryResults.DefectTriple.exists_fullSections_transport`: transport along a homotopy.
* `FieldTheoryResults.DefectTriple.exists_pairTransport`: transport of functors of two variables.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {V S W W₁ : SSet.{u}} {q : V ⟶ S}

/-- Sections with nothing prescribed are relative sections on the empty part. -/
theorem fullSections_eq_relativeSections (v : W ⟶ S) (P : (W ⟶ V) → Prop)
    (B : ((⊥ : W.Subcomplex) : SSet.{u}) ⟶ V) :
    fullSections q v {x | P ((homVertexEquiv W V).symm x)} =
      relativeSections q v P (⊥ : W.Subcomplex).ι B := by
  refine le_antisymm (le_inf le_rfl ?_) inf_le_left
  intro d x _
  have h : Subcomplex.range (𝟙 ((ihom W).obj V)) ≤
      fibre ((MonoidalClosed.pre (⊥ : W.Subcomplex).ι).app V)
        (homVertexEquiv ((⊥ : W.Subcomplex) : SSet.{u}) V B) := by
    refine range_le_fibre _ _ _ (MonoidalClosed.uncurry_injective ?_)
    have : IsEmpty ((((⊥ : W.Subcomplex) : SSet.{u}) ⊗ (ihom W).obj V) _⦋0⦌) :=
      ⟨fun z => z.1.2.elim⟩
    exact hom_ext_of_isEmpty_vertex _ _
  exact h d ⟨x, rfl⟩

/-- **Restriction along `j` is an equivalence** of the sections that send the components of `H`
to coCartesian edges. -/
theorem exists_fullSections_transport [Quasicategory S] (hq : IsCoCartesianFibration q)
    (v : W ⟶ S) (P : (W ⟶ V) → Prop) {j : W₁ ⟶ W} [Mono j] {σ : W ⟶ W₁} {H : W ⊗ Δ[1] ⟶ W}
    {H₁ : W₁ ⊗ Δ[1] ⟶ W₁} (hσ : ι₀ ≫ H = σ ≫ j) (hH : ι₁ ≫ H = 𝟙 W)
    (hH₁ : H₁ ≫ j = j ▷ Δ[1] ≫ H) (P₁ : (W₁ ⟶ V) → Prop)
    (hres : ∀ f : W ⟶ V, f ≫ q = v → P f → P₁ (j ≫ f))
    (hPH : ∀ f : W ⟶ V, f ≫ q = v → P f → ∀ w : W _⦋0⦌,
      IsCoCartesianEdge q (yonedaEquiv (lift (SSet.const w) (𝟙 Δ[1]) ≫ H ≫ f)))
    (hP₁H : ∀ g : W₁ ⟶ V, g ≫ q = j ≫ v → P₁ g → ∀ w : W₁ _⦋0⦌,
      IsCoCartesianEdge q (yonedaEquiv (lift (SSet.const w) (𝟙 Δ[1]) ≫ H₁ ≫ g)))
    (hend : ∀ (g : W₁ ⟶ V) (L : W ⊗ Δ[1] ⟶ V), g ≫ q = j ≫ v → P₁ g → ι₀ ≫ L = σ ≫ g →
      L ≫ q = H ≫ v →
      (∀ w : W _⦋0⦌,
        IsCoCartesianEdge q (yonedaEquiv (lift (SSet.const w) (𝟙 Δ[1]) ≫ L))) →
      P (ι₁ ≫ L)) :
    ∃ i : (fullSections q v {x | P ((homVertexEquiv W V).symm x)} : SSet.{u}) ⟶
        (fullSections q (j ≫ v) {x | P₁ ((homVertexEquiv W₁ V).symm x)} : SSet.{u}),
      i ≫ (fullSections q (j ≫ v) {x | P₁ ((homVertexEquiv W₁ V).symm x)}).ι =
          (fullSections q v {x | P ((homVertexEquiv W V).symm x)}).ι ≫
            (MonoidalClosed.pre j).app V ∧
        IsEquivalence i := by
  let A : SSet.{u} := ((⊥ : W.Subcomplex) : SSet.{u})
  let A₁ : SSet.{u} := ((⊥ : W₁.Subcomplex) : SSet.{u})
  have hA : IsEmpty (A _⦋0⦌) := ⟨fun x => x.2.elim⟩
  have hA₁ : IsEmpty (A₁ _⦋0⦌) := ⟨fun x => x.2.elim⟩
  have : IsEmpty ((A ⊗ Δ[1] : SSet.{u}) _⦋0⦌) := ⟨fun x => hA.false x.1⟩
  have : IsEmpty ((A₁ ⊗ Δ[1] : SSet.{u}) _⦋0⦌) := ⟨fun x => hA₁.false x.1⟩
  obtain ⟨B⟩ := nonempty_hom_of_isEmpty (X := A) V
  obtain ⟨jA⟩ := nonempty_hom_of_isEmpty (X := A₁) A
  obtain ⟨σA⟩ := nonempty_hom_of_isEmpty (X := A) A₁
  obtain ⟨HA⟩ := nonempty_hom_of_isEmpty (X := A ⊗ Δ[1]) A
  obtain ⟨HA₁⟩ := nonempty_hom_of_isEmpty (X := A₁ ⊗ Δ[1]) A₁
  rw [fullSections_eq_relativeSections v P B,
    fullSections_eq_relativeSections (j ≫ v) P₁ (jA ≫ B)]
  exact exists_transport_isEquivalence hq (σA := σA) (HA := HA) (HA₁ := HA₁) hσ hH
    (hom_ext_of_isEmpty_vertex _ _) (hom_ext_of_isEmpty_vertex _ _)
    (hom_ext_of_isEmpty_vertex _ _) hH₁ (hom_ext_of_isEmpty_vertex _ _)
    (hom_ext_of_isEmpty_vertex _ _) (fun a => hA.false a |>.elim) P₁ hres hPH hP₁H hend

variable {E : SSet.{u}} {p : E ⟶ NFin.{u}} {E₁ : E.Subcomplex}
variable {J J₁ : Type u} [Category.{0} J] [Category.{0} J₁]

/-- **Transport of functors of two variables.**  Let `r` be a coreflection of `J` onto `J₁` with
counits in the class `I` and let `E` split towards `E₁`.  Restriction is an equivalence of the
functors of two variables on `J` and `E` and on `J₁` and `E₁` that send pairs in `I` and
coCartesian to coCartesian edges. -/
theorem exists_pairTransport {q : V ⟶ NFin.{u}} (hq : IsCoCartesianFibration q)
    (G : nerve J ⟶ NFin.{u}) (I : ∀ {a b : J}, (a ⟶ b) → Prop) (i : J₁ ⥤ J)
    [Mono (nerveMap i)] (r : J ⥤ J₁) (ε : r ⋙ i ⟶ 𝟭 J) (ε₁ : i ⋙ r ⟶ 𝟭 J₁)
    (hε₁ : ∀ X, i.map (ε₁.app X) = ε.app (i.obj X)) (hεI : ∀ X, I (ε.app X))
    (hrI : ∀ {a b : J} (f : a ⟶ b), I f → I (i.map (r.map f)))
    (σE : E ⟶ (E₁ : SSet.{u})) (H : E ⊗ Δ[1] ⟶ E)
    (H₁ : (E₁ : SSet.{u}) ⊗ Δ[1] ⟶ E₁) (hH₁ : H₁ ≫ E₁.ι = E₁.ι ▷ Δ[1] ≫ H)
    (hσ : ι₀ ≫ H = σE ≫ E₁.ι) (hH : ι₁ ≫ H = 𝟙 E)
    (hHc : ∀ x : E _⦋0⦌, IsCoCartesianEdge p (yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ H)))
    (hσc : ∀ e : E _⦋1⦌, IsCoCartesianEdge p e → IsCoCartesianEdge p (σE.app _ e).1) :
    ∃ t : (fullSections q (smashProj G p)
          {x | ∀ (a b : J) (f : a ⟶ b) (e' : E _⦋1⦌), I f → IsCoCartesianEdge p e' →
            IsCoCartesianEdge q (((homVertexEquiv (nerve J ⊗ E) V).symm x).app (op ⦋1⦌)
              (ComposableArrows.mk₁ f, e'))} : SSet.{u}) ⟶
        (fullSections q ((nerveMap i ⊗ₘ E₁.ι) ≫ smashProj G p)
          {x | ∀ (a b : J₁) (f : a ⟶ b) (e' : (E₁ : SSet.{u}) _⦋1⦌), I (i.map f) →
            IsCoCartesianEdge p e'.1 →
            IsCoCartesianEdge q (((homVertexEquiv (nerve J₁ ⊗ (E₁ : SSet.{u})) V).symm x).app
              (op ⦋1⦌) (ComposableArrows.mk₁ f, e'))} : SSet.{u}),
      t ≫ Subfunctor.ι _ =
          Subfunctor.ι _ ≫ (MonoidalClosed.pre (nerveMap i ⊗ₘ E₁.ι)).app V ∧
        IsEquivalence t := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  let K := nerveHomotopy ε
  let K₁ := nerveHomotopy ε₁
  let W := nerve J ⊗ E
  let W₁ := nerve J₁ ⊗ (E₁ : SSet.{u})
  let HW : W ⊗ Δ[1] ⟶ W := lift (fst _ E ▷ Δ[1] ≫ K) (snd _ E ▷ Δ[1] ≫ H)
  let HW₁ : W₁ ⊗ Δ[1] ⟶ W₁ :=
    lift (fst _ (E₁ : SSet.{u}) ▷ Δ[1] ≫ K₁) (snd _ _ ▷ Δ[1] ≫ H₁)
  have hK₁ : K₁ ≫ nerveMap i = nerveMap i ▷ Δ[1] ≫ K := by
    refine cylinder_hom_ext ?_ ?_ fun x => ?_
    · rw [ι₀_comp_assoc, ι₀_nerveHomotopy_assoc, ι₀_nerveHomotopy]
      rfl
    · rw [ι₁_comp_assoc, ι₁_nerveHomotopy_assoc, ι₁_nerveHomotopy]
      rfl
    · change _ = K.app _ ((nerveMap i).app _ ((nerve J₁).σ 0 x),
        SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))
      refine Eq.trans ?_ (congrArg (fun z => K.app (op ⦋1⦌) (z, _))
        (σ_naturality_apply (nerveMap i) 0 x)).symm
      refine (congrArg ((nerveMap i).app _) (nerveHomotopy_app_σ _ x)).trans ?_
      refine (nerveMap_app_mk₁ _ _).trans
        (Eq.trans ?_ (nerveHomotopy_app_σ ε ((nerveMap i).app _ x)).symm)
      obtain ⟨X, rfl⟩ := ComposableArrows.mk₀_surjective x
      exact congrArg ComposableArrows.mk₁ (hε₁ X)
  have : Mono (nerveMap i ⊗ₘ E₁.ι) := by
    rw [MonoidalCategory.tensorHom_def]
    have := mono_whiskerRight (m := nerveMap i) (E₁ : SSet.{u})
    have : Mono (nerve J ◁ E₁.ι) := ⟨fun g g' e => CartesianMonoidalCategory.hom_ext _ _
      (by rw [← whiskerLeft_fst (nerve J) E₁.ι]; exact congrArg (· ≫ fst (nerve J) E) e)
      (by
        rw [← cancel_mono E₁.ι, Category.assoc, Category.assoc,
          ← whiskerLeft_snd (nerve J) E₁.ι]
        exact congrArg (· ≫ snd (nerve J) E) e)⟩
    infer_instance
  have hcomp : ∀ (x : (nerve J) _⦋0⦌) (a : E _⦋0⦌),
      lift (SSet.const ((x, a) : (W : SSet.{u}) _⦋0⦌)) (𝟙 Δ[1]) ≫ HW =
        lift (lift (SSet.const x) (𝟙 _) ≫ K) (lift (SSet.const a) (𝟙 _) ≫ H) := fun x a => by
    ext n t <;> rfl
  have hcomp₁ : ∀ (x : (nerve J₁) _⦋0⦌) (a : (E₁ : SSet.{u}) _⦋0⦌),
      lift (SSet.const ((x, a) : (W₁ : SSet.{u}) _⦋0⦌)) (𝟙 Δ[1]) ≫ HW₁ =
        lift (lift (SSet.const x) (𝟙 _) ≫ K₁) (lift (SSet.const a) (𝟙 _) ≫ H₁) := fun x a => by
    ext n t <;> rfl
  refine exists_fullSections_transport hq (smashProj G p)
    (fun f => ∀ (a b : J) (φ : a ⟶ b) (e' : E _⦋1⦌), I φ → IsCoCartesianEdge p e' →
      IsCoCartesianEdge q (f.app (op ⦋1⦌) (ComposableArrows.mk₁ φ, e')))
    (σ := nerveMap r ⊗ₘ σE) (H := HW) (H₁ := HW₁) ?_ ?_ ?_
    (fun g => ∀ (a b : J₁) (φ : a ⟶ b) (e' : (E₁ : SSet.{u}) _⦋1⦌), I (i.map φ) →
      IsCoCartesianEdge p e'.1 →
        IsCoCartesianEdge q (g.app (op ⦋1⦌) (ComposableArrows.mk₁ φ, e')))
    (fun f _ hf a b φ e' hφ he' => ?_) (fun f _ hf w => ?_) (fun g _ hg w => ?_)
    fun g L _ hg h₀ _ hL a b φ e' hφ he' => ?_
  · simp only [HW]
    rw [tensorHom_comp_tensorHom, comp_lift, ι₀_comp_assoc, ι₀_comp_assoc, ι₀_nerveHomotopy, hσ]
    rfl
  · simp only [HW]
    rw [comp_lift, ι₁_comp_assoc, ι₁_comp_assoc, ι₁_nerveHomotopy, hH, Category.comp_id]
    exact lift_fst_snd
  · simp only [HW₁, HW]
    rw [lift_map, comp_lift, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
      tensorHom_fst, tensorHom_snd, comp_whiskerRight_assoc, comp_whiskerRight_assoc,
      Category.assoc, Category.assoc, hK₁, hH₁]
  · refine (congrArg (fun z => IsCoCartesianEdge q (f.app (op ⦋1⦌) (z, _)))
      (nerveMap_app_mk₁ i φ)).mpr (hf _ _ (i.map φ) e'.1 hφ he')
  · obtain ⟨x, a⟩ := w
    obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective x
    refine (congrArg (IsCoCartesianEdge q) ((congrArg SSet.yonedaEquiv
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ f) (hcomp _ a)))).trans
        (SSet.yonedaEquiv_comp _ f))).mpr ?_
    refine (congrArg (fun z => IsCoCartesianEdge q (f.app (op ⦋1⦌) (z, _)))
      (nerveHomotopy_component ε (nerveEquiv.symm X))).mpr ?_
    exact hf _ _ _ _ (hεI X) (hHc a)
  · obtain ⟨x, a⟩ := w
    obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective x
    refine (congrArg (IsCoCartesianEdge q) ((congrArg SSet.yonedaEquiv
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ g) (hcomp₁ _ a)))).trans
        (SSet.yonedaEquiv_comp _ g))).mpr ?_
    refine (congrArg (fun z => IsCoCartesianEdge q (g.app (op ⦋1⦌) (z, _)))
      (nerveHomotopy_component ε₁ (nerveEquiv.symm X))).mpr ?_
    refine hg _ _ _ _ ((hε₁ X).symm ▸ hεI _) ((congrArg (IsCoCartesianEdge p) ?_).mpr (hHc a.1))
    refine (SSet.yonedaEquiv_comp (lift (SSet.const a) (𝟙 _) ≫ H₁) E₁.ι).symm.trans ?_
    rw [Category.assoc, hH₁, lift_whiskerRight_assoc, const_comp]
    rfl
  · refine isCoCartesianEdge_app_end hq.1 L (ComposableArrows.mk₁ φ, e') ?_ hL
    rw [h₀]
    refine (congrArg (fun z => IsCoCartesianEdge q (g.app (op ⦋1⦌) (z, σE.app _ e')))
      (nerveMap_app_mk₁ r φ)).mpr ?_
    exact hg _ _ _ _ (hrI φ hφ) (hσc _ he')

end FieldTheoryResults.DefectTriple

end
