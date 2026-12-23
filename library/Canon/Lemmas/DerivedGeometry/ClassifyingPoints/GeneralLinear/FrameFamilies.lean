import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.GeneralLinear.FrameEdges
import Canon.Lemmas.InfinityCat.CoherentSliceRestriction
import Canon.Lemmas.InfinityCat.MarkedFamilies
import Canon.Lemmas.InfinityCat.UniversalArrowInitial

/-!
# Single modules with coCartesian transition maps, and free modules among them

The families of single modules with coCartesian transition maps form a left fibration over semifree
algebras, with free modules of rank `ι` as a section.  The objects under a free module along this
section are the objects under it along free modules whose matrix is invertible.

## Main definitions and results

* `DerivedGeometry.Frame.singleModuleFamilies k`, with its map `moduleValue k` to the family.
* `DerivedGeometry.Frame.freeFamilies k ι`: the section of free modules.
* `DerivedGeometry.Frame.exists_underObjects_iso`: the comparison.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  SSet InfinityCat

noncomputable section

namespace DerivedGeometry.Frame

variable (k : Type u) [CommRing k]

/-- The position with one element, over every algebra. -/
abbrev singlePosition : DGAlgebra k ⟶ DGAlgebra k ⊗ NFin.{u + 1} :=
  lift (𝟙 _) (SSet.const (NFin.pt.{u + 1} 1))

/-- The families of single modules with coCartesian transition maps. -/
abbrev singleModuleFamilies : SSet.{u + 1} :=
  (markedFamilies (moduleFamilyProj k) (singlePosition k) Δ[0] : SSet.{u + 1})

/-- The module of a family. -/
def moduleValue : singleModuleFamilies k ⟶ moduleFamily k :=
  lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ markedFamiliesMap (𝟙 _)

variable {k} {L : SSet.{u + 1}}

/-- The module of a map to the families is its family at the point. -/
theorem comp_moduleValue (h : L ⟶ singleModuleFamilies k) :
    h ≫ moduleValue k =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 L) ≫ markedFamiliesMap h := by
  have e := markedFamiliesMap_whiskerLeft (T := Δ[0]) h (𝟙 (singleModuleFamilies k))
  rw [Category.comp_id] at e
  rw [e, moduleValue, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ markedFamiliesMap _) ?_
  ext d x <;> rfl

/-- The module lies over the algebra and the set with one element. -/
theorem comp_moduleValue_proj (h : L ⟶ singleModuleFamilies k) :
    h ≫ moduleValue k ≫ moduleFamilyProj k =
      lift (h ≫ markedFamiliesProj _ _ _) (SSet.const (NFin.pt.{u + 1} 1)) := by
  rw [← Category.assoc, comp_moduleValue, Category.assoc, markedFamiliesMap_comp,
    lift_snd_assoc, Category.id_comp, comp_lift, comp_const, Category.comp_id]

/-- Maps to the families with one module are equal. -/
theorem hom_ext_moduleValue {h h' : L ⟶ singleModuleFamilies k}
    (e : h ≫ moduleValue k = h' ≫ moduleValue k) : h = h' := by
  refine markedFamilies_hom_ext ?_ ?_
  · rw [comp_moduleValue, comp_moduleValue] at e
    have hid : snd (Δ[0] : SSet.{u + 1}) L ≫
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 L) = 𝟙 _ := by
      refine CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
      rw [Category.assoc, lift_snd, Category.comp_id, Category.id_comp]
    simpa only [← Category.assoc, hid, Category.id_comp] using
      congrArg (snd (Δ[0] : SSet.{u + 1}) L ≫ ·) e
  · have e' := congrArg (· ≫ moduleFamilyProj k ≫ fst _ _) e
    simp only [Category.assoc] at e'
    simpa only [reassoc_of% (comp_moduleValue_proj h), reassoc_of% (comp_moduleValue_proj h'),
      lift_fst] using e'

/-- The edges of the modules are coCartesian. -/
theorem isCoCartesianEdge_moduleValue (e : (singleModuleFamilies k) _⦋1⦌) :
    IsCoCartesianEdge (moduleFamilyProj k) ((moduleValue k).app _ e) := by
  have h := isCoCartesianEdge_markedFamiliesMap (𝟙 (singleModuleFamilies k))
    (stdSimplex.obj₀Equiv.symm 0) e
  exact (congrArg (fun z => IsCoCartesianEdge (moduleFamilyProj k)
    ((markedFamiliesMap (𝟙 (singleModuleFamilies k))).app _ (z, e)))
    (SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _)).mp h

/-- **A single module with coCartesian edges is a map to the families.** -/
theorem exists_comp_moduleValue_eq (G : L ⟶ moduleFamily k)
    (hN : G ≫ moduleFamilyToNFin k = SSet.const (NFin.pt.{u + 1} 1))
    (hG : ∀ e : L _⦋1⦌, IsCoCartesianEdge (moduleFamilyProj k) (G.app _ e)) :
    ∃ h : L ⟶ singleModuleFamilies k, h ≫ moduleValue k = G := by
  obtain ⟨h, hh, -⟩ := exists_hom_markedFamilies (q := moduleFamilyProj k) (χ := singlePosition k)
    (T := Δ[0]) (snd _ L ≫ G) (G ≫ moduleFamilyToAlgebra k) (by
      simp only [Category.assoc, moduleFamilyProj, comp_lift, hN, Category.comp_id, comp_const])
    (fun t e => hG e)
  refine ⟨h, ?_⟩
  rw [comp_moduleValue, hh, lift_snd_assoc, Category.id_comp]

variable [Algebra ℚ k] {ι : Type u}

variable (k ι) in
/-- Free modules, as a section of the families. -/
theorem exists_freeFamilies :
    ∃ s : DGAlgebra k ⟶ singleModuleFamilies k,
      s ≫ moduleValue k = freeSection (fun _ : ι => (0 : ℤ)) :=
  exists_comp_moduleValue_eq _ (freeSection_toNFin _) (isCoCartesianEdge_freeSection _)

variable (k ι) in
/-- The section of free modules. -/
def freeFamilies : DGAlgebra k ⟶ singleModuleFamilies k :=
  (exists_freeFamilies k ι).choose

/-- Its modules are the free modules. -/
theorem freeFamilies_moduleValue :
    freeFamilies k ι ≫ moduleValue k =
      CoherentNerve.mapOfEnriched (functor k ι) ≫ toFamily k ι :=
  (exists_freeFamilies k ι).choose_spec.trans (functor_comp_inclusion (k := k) (ι := ι)).symm

/-- The free families form a section. -/
theorem freeFamilies_proj :
    freeFamilies k ι ≫ markedFamiliesProj _ _ _ = 𝟙 (DGAlgebra k) := by
  have h := congrArg (· ≫ fst _ _) (comp_moduleValue_proj (freeFamilies k ι))
  simp only [lift_fst, Category.assoc] at h
  have hf : freeFamilies k ι ≫ moduleValue k = freeSection (fun _ : ι => (0 : ℤ)) :=
    (exists_freeFamilies k ι).choose_spec
  rw [← h, ← Category.assoc, hf]
  show freeSection (fun _ : ι => (0 : ℤ)) ≫ moduleFamilyProj k ≫ fst _ _ = 𝟙 _
  rw [moduleFamilyProj, lift_fst, freeSection_toAlgebra]

section Cylinder

variable {K : SSet.{u + 1}}

/-- The two ways around a commutative square on simplices. -/
theorem app_eq_of_comp_eq {A B N M : SSet.{u + 1}} {i : A ⟶ B} {F : B ⟶ M} {g : A ⟶ N} {j : N ⟶ M}
    (h : i ≫ F = g ≫ j) {d : SimplexCategoryᵒᵖ} (a : A.obj d) :
    j.app d (g.app d a) = F.app d (i.app d a) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app h d) a).symm

/-- The vertices of a cylinder are at its ends. -/
theorem cylinder_vertex_cases (z : (K ⊗ Δ[1] : SSet.{u + 1}) _⦋0⦌) :
    (∃ u, (SSet.ι₀ : K ⟶ K ⊗ Δ[1]).app _ u = z) ∨ ∃ u, (SSet.ι₁ : K ⟶ K ⊗ Δ[1]).app _ u = z := by
  obtain ⟨a, b⟩ := z
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective b
  fin_cases i
  · exact Or.inl ⟨a, Prod.ext rfl (SSet.stdSimplex.ext _ _ fun _ => rfl)⟩
  · exact Or.inr ⟨a, Prod.ext rfl (SSet.stdSimplex.ext _ _ fun _ => rfl)⟩

/-- The edges of a cylinder lie at its ends or over the arrow. -/
theorem cylinder_edge_cases (z : (K ⊗ Δ[1] : SSet.{u + 1}) _⦋1⦌) :
    (SSet.ι₀ : K ⟶ K ⊗ Δ[1]).app _ z.1 = z ∨ (SSet.ι₁ : K ⟶ K ⊗ Δ[1]).app _ z.1 = z ∨
      z.2 = SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1})) := by
  have hle : stdSimplex.asOrderHom z.2 0 ≤ stdSimplex.asOrderHom z.2 1 :=
    (stdSimplex.asOrderHom z.2).monotone (Fin.zero_le _)
  rcases Fin.exists_fin_two.1 ⟨stdSimplex.asOrderHom z.2 0, rfl⟩ with h₀ | h₀ <;>
    rcases Fin.exists_fin_two.1 ⟨stdSimplex.asOrderHom z.2 1, rfl⟩ with h₁ | h₁
  · exact Or.inl (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun i => by
      fin_cases i <;> [exact h₀.symm; exact h₁.symm]))
  · exact Or.inr (Or.inr (SSet.stdSimplex.ext _ _ fun i => by
      fin_cases i <;> [exact h₀; exact h₁]))
  · exact absurd (h₀ ▸ h₁ ▸ hle) (by decide)
  · exact Or.inr (Or.inl (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun i => by
      fin_cases i <;> [exact h₀.symm; exact h₁.symm])))

end Cylinder

variable (R : (frameModules k ι).Obj)

/-- The objects under a free module along free modules. -/
abbrev framesUnder : SSet.{u + 1} :=
  underObjects (CoherentNerve.mapOfEnriched (functor k ι)) (CoherentNerve.vertexOf R)

/-- The arrow of an object under a free module. -/
abbrev frameArrow (x : (framesUnder R) _⦋0⦌) :
    (SimplicialNerve (frameModules k ι).Obj) _⦋1⦌ :=
  (underObjects.homotopy (𝟙 (framesUnder R))).app _
    ((framesUnder R).σ 0 x, SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1})))

/-- The objects whose arrow is coCartesian in the family. -/
abbrev coCartesianArrows : Set ((framesUnder R) _⦋0⦌) :=
  {x | IsCoCartesianEdge (moduleFamilyProj k) ((toFamily k ι).app _ (frameArrow R x))}

/-- The free family over an algebra, as a vertex. -/
abbrev freeVertex : (singleModuleFamilies k) _⦋0⦌ :=
  (freeFamilies k ι).app _ (CoherentNerve.vertexOf (C := (semifreeAlgebras k).Obj) R)

/-- The free module functor takes the vertex of an algebra to that of its free module. -/
theorem functor_vertexOf (X : (semifreeAlgebras k).Obj) :
    (CoherentNerve.mapOfEnriched (functor k ι)).app (op ⦋0⦌) (CoherentNerve.vertexOf X) =
      CoherentNerve.vertexOf ((functor k ι).obj X) :=
  CoherentNerve.vertexOf_mapOfEnriched (functor k ι) X

/-- The module of the free family. -/
theorem moduleValue_freeVertex :
    (moduleValue k).app _ (freeVertex R) = (toFamily k ι).app _ (CoherentNerve.vertexOf R) := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (freeFamilies_moduleValue (k := k) (ι := ι)) (op ⦋0⦌))
    (CoherentNerve.vertexOf (C := (semifreeAlgebras k).Obj) R)
  refine h.trans (congrArg ((toFamily k ι).app (op ⦋0⦌)) ?_)
  exact functor_vertexOf (k := k) (ι := ι) R

/-- **The objects under a free family are the objects under the free module with coCartesian
arrow.** -/
theorem exists_underObjects_iso :
    ∃ φ : underObjects (freeFamilies k ι) (freeVertex R) ⟶
        (InfinityCat.fullSubcomplex (framesUnder R) (coCartesianArrows R) : SSet.{u + 1}),
      IsIso φ ∧
        φ ≫ (InfinityCat.fullSubcomplex (framesUnder R) (coCartesianArrows R)).ι ≫ underObjects.base _ _ =
          underObjects.base _ _ ∧
        (φ ≫ (InfinityCat.fullSubcomplex (framesUnder R) (coCartesianArrows R)).ι) ▷ Δ[1] ≫
            underObjects.homotopy (𝟙 (framesUnder R)) ≫ toFamily k ι =
          underObjects.homotopy (𝟙 (underObjects (freeFamilies k ι) (freeVertex R))) ≫
            moduleValue k := by
  let s := freeFamilies k ι
  let G₀ := CoherentNerve.mapOfEnriched (functor k ι)
  let U := underObjects s (freeVertex R)
  let W := framesUnder R
  let V : W.Subcomplex := InfinityCat.fullSubcomplex W (coCartesianArrows R)
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1}) := quasicategory_tensorObj _ _
  -- the family of arrows out of the free family consists of free modules
  obtain ⟨hU₀, hU₁⟩ := underObjects.homotopy_ends (𝟙 U)
  have hs : (underObjects.base s (freeVertex R) ≫ s) ≫ moduleValue k =
      (underObjects.base s (freeVertex R) ≫ G₀) ≫ toFamily k ι :=
    (Category.assoc _ _ _).trans ((congrArg (underObjects.base s (freeVertex R) ≫ ·)
      (freeFamilies_moduleValue (k := k) (ι := ι))).trans (Category.assoc _ _ _).symm)
  rw [Category.id_comp] at hU₁
  let K := underObjects.homotopy (𝟙 U) ≫ moduleValue k
  have hK₀ : ι₀ ≫ K = SSet.const (CoherentNerve.vertexOf R) ≫ toFamily k ι := by
    rw [← Category.assoc, hU₀, const_comp, moduleValue_freeVertex, const_comp]
  have hK₁ : ι₁ ≫ K = (underObjects.base s (freeVertex R) ≫ G₀) ≫ toFamily k ι := by
    rw [← Category.assoc, hU₁, hs]
  have hKN : K ≫ moduleFamilyToNFin k = SSet.const (NFin.pt.{u + 1} 1) := by
    have h := congrArg (· ≫ snd _ _) (comp_moduleValue_proj (underObjects.homotopy (𝟙 U)))
    simpa only [K, moduleFamilyProj, Category.assoc, lift_snd] using h
  obtain ⟨G, hG⟩ := exists_comp_toFamily_eq (ι := ι) K (fun z => by
    rcases cylinder_vertex_cases z with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact ⟨_, app_eq_of_comp_eq hK₀ a⟩
    · exact ⟨_, app_eq_of_comp_eq hK₁ a⟩) hKN
  let φ₀ : U ⟶ W := underObjects.mk (underObjects.base s (freeVertex R)) G
    ((cancel_mono (toFamily k ι)).1 (by rw [Category.assoc, hG, hK₀]))
    ((cancel_mono (toFamily k ι)).1 (by rw [Category.assoc, hG, hK₁]; rfl))
  have hφ₀ : φ₀ ▷ Δ[1] ≫ underObjects.homotopy (𝟙 W) = G := by
    exact (underObjects.homotopy_comp φ₀ (𝟙 W)).symm.trans
      ((congrArg underObjects.homotopy (Category.comp_id φ₀)).trans (underObjects.homotopy_mk _ _ _ _))
  have harrow : ∀ a : U _⦋0⦌, frameArrow R (φ₀.app _ a) =
      G.app _ (U.σ 0 a, SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1}))) := fun a => by
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hφ₀ (op ⦋1⦌)) _)
    exact congrArg (fun w => (underObjects.homotopy (𝟙 W)).app _ (w, _))
      (SSet.σ_naturality_apply φ₀ 0 a).symm
  have hφV : Subcomplex.range φ₀ ≤ V := by
    rintro d _ ⟨x, rfl⟩ v
    rw [← NatTrans.naturality_apply]
    show IsCoCartesianEdge _ _
    rw [harrow]
    exact (congrArg (IsCoCartesianEdge (moduleFamilyProj k)) (app_eq_of_comp_eq hG _)).mp
      (isCoCartesianEdge_moduleValue _)
  let φ : U ⟶ (V : SSet.{u + 1}) := Subcomplex.lift φ₀ hφV
  -- the family of arrows of such objects has coCartesian edges
  let K' := underObjects.homotopy V.ι ≫ toFamily k ι
  obtain ⟨hV₀, hV₁⟩ := underObjects.homotopy_ends V.ι
  have hK'₁ : ∀ e : (V : SSet.{u + 1}) _⦋1⦌, IsCoCartesianEdge (moduleFamilyProj k)
      (K'.app _ ((SSet.ι₁ : (V : SSet.{u + 1}) ⟶ _).app _ e)) := fun e => by
    rw [← NatTrans.comp_app_apply, ← Category.assoc, hV₁]
    exact isCoCartesianEdge_freeSection (k := k) (fun _ : ι => (0 : ℤ))
      ((V.ι ≫ underObjects.base _ _).app _ e)
  have hK'e : ∀ z, IsCoCartesianEdge (moduleFamilyProj k) (K'.app _ z) := fun z => by
    obtain ⟨e, θ⟩ := z
    rcases cylinder_edge_cases (K := (V : SSet.{u + 1})) (e, θ) with h | h | h
    · rw [← h, ← NatTrans.comp_app_apply, ← Category.assoc, hV₀, const_comp, const_app_one]
      exact isCoCartesianEdge_σ (innerFibration_moduleFamilyProj k) _
    · rw [← h]
      exact hK'₁ _
    · subst h
      let ζ := SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1}))
      let τ : ((V : SSet.{u + 1}) ⊗ Δ[1] : SSet.{u + 1}) _⦋2⦌ :=
        ((V : SSet.{u + 1}).σ 0 e, (Δ[1] : SSet.{u + 1}).σ 1 ζ)
      have h₂ : ((V : SSet.{u + 1}) ⊗ Δ[1] : SSet.{u + 1}).δ 2 τ =
          ((V : SSet.{u + 1}).σ 0 ((V : SSet.{u + 1}).δ 1 e), ζ) :=
        Prod.ext (δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := 0) (by decide) e)
          (δ_comp_σ_succ_apply (1 : Fin 2) ζ)
      have h₀ : ((V : SSet.{u + 1}) ⊗ Δ[1] : SSet.{u + 1}).δ 0 τ =
          (SSet.ι₁ : (V : SSet.{u + 1}) ⟶ _).app _ e :=
        Prod.ext (δ_comp_σ_self_apply (0 : Fin 2) e) (SSet.stdSimplex.ext _ _ fun i => by
          fin_cases i <;> rfl)
      have h₁ : ((V : SSet.{u + 1}) ⊗ Δ[1] : SSet.{u + 1}).δ 1 τ = (e, ζ) :=
        Prod.ext (δ_comp_σ_succ_apply (0 : Fin 2) e) (δ_comp_σ_self_apply (1 : Fin 2) ζ)
      have key := IsCoCartesianEdge.long_of_triangle (innerFibration_moduleFamilyProj k)
        (K'.app _ τ) (by
          rw [← SSet.δ_naturality_apply, h₂]
          have hv : ((V : SSet.{u + 1}).δ 1 e).1 ∈ coCartesianArrows R :=
            (vertex_mem_fullSubcomplex_iff _).1 ((V : SSet.{u + 1}).δ 1 e).2
          refine (congrArg (IsCoCartesianEdge (moduleFamilyProj k)) ?_).mp hv
          show (toFamily k ι).app _ (frameArrow R _) = _
          refine congrArg ((toFamily k ι).app (op ⦋1⦌)) ?_
          rw [← Category.comp_id V.ι, underObjects.homotopy_comp]
          rfl)
        (by rw [← SSet.δ_naturality_apply, h₀]; exact hK'₁ e)
      rwa [← SSet.δ_naturality_apply, h₁] at key
  have hK'N : K' ≫ moduleFamilyToNFin k = SSet.const (NFin.pt.{u + 1} 1) := by
    rw [Category.assoc, toFamily_toNFin, comp_const]
  obtain ⟨H, hH⟩ := exists_comp_moduleValue_eq K' hK'N hK'e
  let ψ : (V : SSet.{u + 1}) ⟶ U := underObjects.mk (V.ι ≫ underObjects.base _ _) H
    (hom_ext_moduleValue (by
      rw [Category.assoc, hH, ← Category.assoc, hV₀, const_comp, const_comp,
        moduleValue_freeVertex]))
    (hom_ext_moduleValue (by
      rw [Category.assoc, hH, ← Category.assoc, hV₁]
      simp only [Category.assoc, s, freeFamilies_moduleValue]
      exact (Category.assoc _ _ _).symm))
  have hφι : φ ≫ V.ι = φ₀ := Subcomplex.lift_ι _ _
  have hφb : φ₀ ≫ underObjects.base _ _ = underObjects.base s (freeVertex R) :=
    underObjects.mk_base _ _ _ _
  have hφh : underObjects.homotopy φ₀ ≫ toFamily k ι = K :=
    (congrArg (· ≫ toFamily k ι) (underObjects.homotopy_mk _ _ _ _)).trans hG
  have hψb : ψ ≫ underObjects.base s (freeVertex R) = V.ι ≫ underObjects.base _ _ :=
    underObjects.mk_base _ _ _ _
  have hψh : underObjects.homotopy ψ ≫ moduleValue k = K' :=
    (congrArg (· ≫ moduleValue k) (underObjects.homotopy_mk _ _ _ _)).trans hH
  have h₁ : φ ≫ ψ = 𝟙 U := by
    refine underObjects.hom_ext ?_ (hom_ext_moduleValue ?_)
    · exact (Category.assoc _ _ _).trans ((congrArg (φ ≫ ·) hψb).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ underObjects.base _ _) hφι).trans
          (hφb.trans (Category.id_comp _).symm))))
    · rw [underObjects.homotopy_comp, Category.assoc, hψh, ← Category.assoc,
        ← underObjects.homotopy_comp, hφι]
      exact hφh
  have h₂ : ψ ≫ φ = 𝟙 (V : SSet.{u + 1}) := by
    rw [← cancel_mono V.ι, Category.assoc, hφι, Category.id_comp]
    refine underObjects.hom_ext ?_ ((cancel_mono (toFamily k ι)).1 ?_)
    · exact (Category.assoc _ _ _).trans ((congrArg (ψ ≫ ·) hφb).trans hψb)
    · rw [underObjects.homotopy_comp, Category.assoc, hφh]
      show ψ ▷ Δ[1] ≫ underObjects.homotopy (𝟙 U) ≫ moduleValue k = _
      rw [← Category.assoc, ← underObjects.homotopy_comp, Category.comp_id]
      exact hψh
  refine ⟨φ, ⟨ψ, h₁, h₂⟩, ?_, ?_⟩
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ underObjects.base _ _) hφι).trans hφb)
  · rw [hφι, ← Category.assoc, hφ₀]
    exact hG

end DerivedGeometry.Frame

end
