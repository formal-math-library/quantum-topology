import Canon.Lemmas.DerivedGeometry.Cotangent.Formal.Deform
import Canon.Lemmas.DerivedGeometry.Cotangent.Formal.ProductInvariance
import Canon.Lemmas.InfinityCat.LeftFibrationInvertible
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.StronglyInitialInvariant

/-!
# A rigid initial object under a triangle

An object under the triangle of a map whose comparison edge is invertible has an invertible edge
to a rigid one: the sweep moves its tetrahedron and side, restriction along the zero module moves
the pair, and restriction to the outer part of the prism moves the diagram.  In particular an
initial object with invertible comparison can be replaced by a rigid one.

## Main results

* `DerivedGeometry.Cotangent.exists_rigid_edge`, `DerivedGeometry.Cotangent.exists_rigid_isStronglyInitial`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite

noncomputable section

namespace InfinityCat.LocalizationExistence

/-- The last side of a square in a quasicategory is invertible when the other three are. -/
theorem isInvertibleEdge_lastSide {E : SSet.{u}} [SSet.Quasicategory E] (H : Δ[1] ⊗ Δ[1] ⟶ E)
    (h₀ : E.IsInvertibleEdge ((sqEdge zero_le_one (le_refl 0)).map H).edge)
    (h₁ : E.IsInvertibleEdge ((sqEdge (le_refl 1) zero_le_one).map H).edge)
    (h₂ : E.IsInvertibleEdge ((sqEdge (le_refl 0) zero_le_one).map H).edge) :
    E.IsInvertibleEdge ((sqEdge zero_le_one (le_refl 1)).map H).edge := by
  rw [SSet.isInvertibleEdge_iff_isIso_homMk] at h₀ h₁ h₂ ⊢
  have e₁ := SSet.Truncated.HomotopyCategory.homMk_comp_homMk
    ((sqTriangle (le_refl (0 : Fin 2)) zero_le_one zero_le_one (le_refl 1)).map H).toTruncated
  have e₂ := SSet.Truncated.HomotopyCategory.homMk_comp_homMk
    ((sqTriangle (zero_le_one (α := Fin 2)) (le_refl 1) (le_refl 0) zero_le_one).map H).toTruncated
  exact IsIso.of_isIso_fac_left (f := _) (h := _)
    (hh := inferInstanceAs (IsIso (_ ≫ _))) (e₁.trans e₂.symm)

end InfinityCat.LocalizationExistence

namespace DerivedGeometry.Cotangent

open Prism InfinityCat

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces

variable {k : Type u} [CommRing k] {f : (animatedAlgebraMaps k) _⦋0⦌} {C : SSet.{u + 1}}

/-- Families over the empty simplicial set are rigid. -/
theorem isRigid_bot_comp {T : SSet.{u + 1}} (e : T ⟶ trianglesUnder f) :
    IsRigid ((⊥ : T.Subcomplex).ι ≫ e) where
  top := by
    ext d ⟨_, t⟩
    exact t.2.elim
  side := by
    ext d ⟨_, t⟩
    exact t.2.elim

/-- A family of constant functors, read as a function, is constant. -/
theorem flipHom_comp_constFamilies {Y K : SSet.{u + 1}} (τ : K ⟶ Y) :
    flipHom (τ ≫ constFamilies C) = SSet.const (SSet.diagramVertex τ) := by
  refine uncurry_injective ?_
  rw [flipHom, uncurry_curry, comp_constFamilies, uncurry_curry, uncurry_const,
    SSet.homOfVertex_diagramVertex_eq]
  simp

/-- An edge of pairs is invertible if it is invertible among functors to spaces. -/
theorem isInvertibleEdge_animatedModules (e : (animatedModules k) _⦋1⦌)
    (h : ((ihom (opIndex (PolynomialModuleCat k))).obj
      SSet.infinityCategoryOfSpaces.{u}).IsInvertibleEdge e.1) :
    (animatedModules k).IsInvertibleEdge e := by
  obtain ⟨I⟩ := h
  obtain ⟨g, l, ⟨s⟩, ⟨t⟩⟩ := InfinityCat.isInvertibleEdge_fullSubcomplex e
    ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩
  exact SSet.isInvertibleEdge_of_left_right (SSet.Edge.mk' e) s t

/-- A vertex of the prism is on the top row or on the bottom row, in the outer part. -/
theorem vertex_outer (q : (outer : SSet.{u + 1}) _⦋0⦌) :
    (∃ y, (SSet.stdSimplex.δ (3 : Fin 4) ≫ topOuter).app _ y = q) ∨
      ∃ y, rowOuter.app _ y = q := by
  obtain ⟨⟨c, r⟩, hq⟩ := q
  obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective r
  obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
  · refine Or.inl ⟨c, Subtype.ext ?_⟩
    change ((SSet.stdSimplex.δ (3 : Fin 4) ≫ topSimplex.{u + 1}).app _ c : prism.{u + 1} _⦋0⦌) = _
    rw [δ_three_topSimplex]
    refine Prod.ext rfl (SSet.stdSimplex.ext _ _ fun j => ?_)
    rfl
  · refine Or.inr ⟨c, Subtype.ext ?_⟩
    refine Prod.ext rfl (SSet.stdSimplex.ext _ _ fun j => ?_)
    rfl

/-- An object under the triangle whose comparison edge is invertible has an invertible edge to
a rigid one. -/
theorem exists_rigid_edge (e : (Δ[0] : SSet.{u + 1}) ⟶ trianglesUnder f)
    (hβ : ((ihom (Δ[0] : SSet.{u + 1})).obj (algebraPresheaves k)).IsInvertibleEdge
      (SSet.yonedaEquiv (comparisonEdge ≫ prismDiagram e))) :
    ∃ (d : (Δ[0] : SSet.{u + 1}) ⟶ trianglesUnder f) (E : (trianglesUnder f) _⦋1⦌),
      IsRigid d ∧ (trianglesUnder f).δ 1 E = SSet.yonedaEquiv e ∧
        (trianglesUnder f).δ 0 E = SSet.yonedaEquiv d ∧ (trianglesUnder f).IsInvertibleEdge E := by
  obtain ⟨τ, ρ, ⟨hτ₀, hρ₀⟩, ⟨hτ₁, hρ₁⟩, -, hδ₃, hτρ, hρ, hinv⟩ :=
    exists_sweep e (isRigid_bot_comp (T := Δ[0]) e) hβ
  let ε : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1] ⊗ Δ[0] := lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _)
  have hε : fst (Δ[1] : SSet.{u + 1}) Δ[0] ≫ ε = 𝟙 _ :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp [ε])
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hend : ∀ i : Fin 2, (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) :
      (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫ ε = HomInitial.endMap i Δ[0] :=
    fun i => CartesianMonoidalCategory.hom_ext _ _ (by simp [ε, HomInitial.endMap])
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  let x := SSet.homOfVertex (τ.app _ (SSet.stdSimplex.obj₀Equiv.symm 3))
  have hx₀ : HomInitial.endMap 0 _ ≫ x =
      pairOf e ≫ animatedModules.toAlgebra k ≫ animatedAlgebras.ι k := by
    rw [← SSet.homOfVertex_pre_app_vertex, ← NatTrans.comp_app_apply, hτ₀,
      show ((topSimplex ≫ prismDiagram e).app _ (SSet.stdSimplex.obj₀Equiv.symm 3)) =
        (row 1 ≫ prismDiagram e).app _ (SSet.stdSimplex.obj₀Equiv.symm 2) from
        congrArg ((prismDiagram e).app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun _ => rfl)
          (SSet.stdSimplex.ext _ _ fun _ => rfl)),
      row_one_prismDiagram, flipHom_triangle_app_two, SSet.homOfVertex_diagramVertex_eq]
  -- the algebra moves along an invertible edge
  have hxI : (algebraPresheaves k).IsInvertibleEdge (SSet.yonedaEquiv (ε ≫ x)) := by
    let δδτ := SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.stdSimplex.δ (0 : Fin 4) ≫ τ
    let H : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ algebraPresheaves k :=
      ε ▷ Δ[1] ≫ MonoidalClosed.uncurry δδτ
    have hcol : ∀ i : Fin 2, (algebraPresheaves k).IsInvertibleEdge
        ((LocalizationExistence.sqEdge (le_refl i) zero_le_one).map H).edge := fun i => by
      let q := ε.app _ (SSet.stdSimplex.obj₀Equiv.symm i)
      have h : ((LocalizationExistence.sqEdge (le_refl i) zero_le_one).map H).edge =
          (SSet.evalAt (algebraPresheaves k) q).app _ (SSet.yonedaEquiv δδτ) := by
        rw [← SSet.yonedaEquiv_comp, InfinityCat.comp_evalAt]
        refine congrArg ((MonoidalClosed.uncurry δδτ).app _) (Prod.ext ?_ ?_)
        · exact Prod.ext (SSet.stdSimplex.ext _ _ fun j => by fin_cases j <;> rfl)
            (SSet.stdSimplex.ext _ _ fun j => Subsingleton.elim (α := Fin 1) _ _)
        · exact SSet.stdSimplex.ext _ _ fun j => by fin_cases j <;> rfl
      rw [h]
      exact LocalizationExistence.isInvertibleEdge_app _ hinv
    have h₀ : (algebraPresheaves k).IsInvertibleEdge
        ((LocalizationExistence.sqEdge zero_le_one (le_refl (0 : Fin 2))).map H).edge := by
      have h : ((LocalizationExistence.sqEdge zero_le_one (le_refl (0 : Fin 2))).map H).edge =
          SSet.yonedaEquiv (ε ≫ SSet.homOfVertex ((δδτ).app _
            (SSet.stdSimplex.obj₀Equiv.symm 0))) := by
        rw [SSet.homOfVertex, ← SSet.yonedaEquiv_symm_comp, uncurry_natural_left]
        refine congrArg ((MonoidalClosed.uncurry δδτ).app _) (Prod.ext ?_ ?_)
        · exact Prod.ext (SSet.stdSimplex.ext _ _ fun j => by fin_cases j <;> rfl)
            (SSet.stdSimplex.ext _ _ fun j => Subsingleton.elim (α := Fin 1) _ _)
        · exact SSet.stdSimplex.ext _ _ fun j => by fin_cases j <;> rfl
      have h' : δδτ.app _ (SSet.stdSimplex.obj₀Equiv.symm 0) = (SSet.stdSimplex.δ 3 ≫ τ).app _
          (SSet.stdSimplex.obj₀Equiv.symm 2) := by
        refine congrArg (τ.app _) (SSet.stdSimplex.ext _ _ fun j => ?_)
        obtain rfl := Subsingleton.elim (α := Fin 1) j 0
        rfl
      rw [h, h', hδ₃]
      rw [NatTrans.comp_app_apply, homOfVertex_constFamilies, SSet.comp_const,
        SSet.yonedaEquiv_const_one]
      exact ⟨(SSet.Edge.InvStruct.invStructId _).ofEq (SSet.Edge.id_edge _)⟩
    have h := LocalizationExistence.isInvertibleEdge_lastSide H h₀ (hcol 1) (hcol 0)
    have h' : ((LocalizationExistence.sqEdge zero_le_one (le_refl (1 : Fin 2))).map H).edge =
        SSet.yonedaEquiv (ε ≫ x) := by
      have hv : τ.app _ (SSet.stdSimplex.obj₀Equiv.symm 3) =
          δδτ.app _ (SSet.stdSimplex.obj₀Equiv.symm 1) := by
        refine congrArg (τ.app _) (SSet.stdSimplex.ext _ _ fun j => ?_)
        obtain rfl := Subsingleton.elim (α := Fin 1) j 0
        rfl
      simp only [x]
      rw [hv, SSet.homOfVertex, ← SSet.yonedaEquiv_symm_comp, uncurry_natural_left]
      refine congrArg ((MonoidalClosed.uncurry δδτ).app _) (Prod.ext ?_ ?_)
      · exact Prod.ext (SSet.stdSimplex.ext _ _ fun j => by fin_cases j <;> rfl)
          (SSet.stdSimplex.ext _ _ fun j => Subsingleton.elim (α := Fin 1) _ _)
      · exact SSet.stdSimplex.ext _ _ fun j => by fin_cases j <;> rfl
    rwa [h'] at h
  -- the pair moves along with it
  let zero := opIndexMap (PolynomialModuleCat.zeroModule k)
  have : Mono zero := mono_opIndexMap_zeroModule k
  let p := (pre zero).app SSet.infinityCategoryOfSpaces.{u}
  have hp : ∀ {Z : SSet.{u + 1}} (g : Z ⟶ animatedModules k),
      g ≫ animatedModules.ι k ≫ p = g ≫ animatedModules.toAlgebra k ≫ animatedAlgebras.ι k :=
    fun g => congrArg (g ≫ ·) (SSet.Subcomplex.lift_ι _ _).symm
  let m₀ := SSet.yonedaEquiv (pairOf e ≫ animatedModules.ι k)
  have hsrc : (algebraPresheaves k).δ 1 (SSet.yonedaEquiv (ε ≫ x)) = p.app _ m₀ := by
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hp, ← hx₀, ← hend 0, Category.assoc,
      ← SSet.stdSimplex.yonedaEquiv_δ_comp]
    refine congrArg SSet.yonedaEquiv (congrArg (· ≫ ε ≫ x) ?_)
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_)
    refine SSet.stdSimplex.ext _ _ fun j => ?_
    have key : ∀ a : Fin 1, Fin.succAbove (1 : Fin 2) a = 0 := by decide
    exact key _
  obtain ⟨I⟩ := hxI
  obtain ⟨x', el, ⟨J⟩, hel⟩ := (isIsofibration_pre (Y := SSet.infinityCategoryOfSpaces.{u})
    zero).2.2.2 m₀ _ (SSet.Edge.mk _ hsrc rfl) ⟨I.ofEq rfl⟩
  let l : (Δ[1] : SSet.{u + 1}) ⊗ Δ[0] ⟶ _ := fst _ _ ≫ SSet.yonedaEquiv.symm el.edge
  have hm₀ : m₀ ∈ {F | IsProductPreservingModule k (SSet.homOfVertex F)} :=
    (vertex_mem_fullSubcomplex_iff _).1 ((pairOf e).app _ _).2
  have hlM : SSet.Subcomplex.range l ≤ InfinityCat.fullSubcomplex _
      {F | IsProductPreservingModule k (SSet.homOfVertex F)} :=
    range_le_fullSubcomplex l fun c => by
      obtain ⟨i, hi⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective c.1
      change (SSet.yonedaEquiv.symm el.edge).app _ c.1 ∈ _
      rw [← hi]
      have hc : ∀ i : Fin 2, (SSet.yonedaEquiv.symm el.edge).app _
          (SSet.stdSimplex.obj₀Equiv.symm i) = if i = 0 then m₀ else x' := fun i => by
        obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
        · refine Eq.trans ?_ el.src_eq
          rw [← SSet.yonedaEquiv.apply_symm_apply el.edge, ← SSet.stdSimplex.yonedaEquiv_δ_comp,
            SSet.yonedaEquiv.apply_symm_apply]
          refine congrArg ((SSet.yonedaEquiv.symm el.edge).app _) ?_
          refine SSet.stdSimplex.ext _ _ fun j => ?_
          obtain rfl := Subsingleton.elim (α := Fin 1) j 0
          rfl
        · refine Eq.trans ?_ el.tgt_eq
          rw [← SSet.yonedaEquiv.apply_symm_apply el.edge, ← SSet.stdSimplex.yonedaEquiv_δ_comp,
            SSet.yonedaEquiv.apply_symm_apply]
          refine congrArg ((SSet.yonedaEquiv.symm el.edge).app _) ?_
          refine SSet.stdSimplex.ext _ _ fun j => ?_
          obtain rfl := Subsingleton.elim (α := Fin 1) j 0
          rfl
      rw [hc]
      split_ifs
      · exact hm₀
      · exact isProductPreservingModule_of_invertible el J hm₀
  let M : (Δ[1] : SSet.{u + 1}) ⊗ Δ[0] ⟶ animatedModules k := SSet.Subcomplex.lift l hlM
  have hMι : M ≫ animatedModules.ι k = l := SSet.Subcomplex.lift_ι _ _
  have hMx : M ≫ animatedModules.toAlgebra k ≫ animatedAlgebras.ι k = x := by
    rw [← hp, ← Category.assoc, hMι]
    simp only [l, Category.assoc]
    rw [SSet.yonedaEquiv_symm_comp, hel]
    change fst _ _ ≫ SSet.yonedaEquiv.symm (SSet.yonedaEquiv (ε ≫ x)) = x
    rw [Equiv.symm_apply_apply, reassoc_of% hε]
  have hMI : (animatedModules k).IsInvertibleEdge (SSet.yonedaEquiv (ε ≫ M)) := by
    refine isInvertibleEdge_animatedModules _ ?_
    change SSet.IsInvertibleEdge _ (SSet.yonedaEquiv ((ε ≫ M) ≫ animatedModules.ι k))
    rw [Category.assoc, hMι, show ε ≫ l = SSet.yonedaEquiv.symm el.edge by simp [l, ε],
      Equiv.apply_symm_apply]
    exact ⟨J.ofEq rfl⟩
  have hM₀ : HomInitial.endMap 0 _ ≫ M = pairOf e := by
    rw [← cancel_mono (InfinityCat.fullSubcomplex _ _).ι]
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hMι).trans ?_)
    refine SSet.yonedaEquiv.injective (Eq.trans ?_ el.src_eq)
    rw [← hend 0]
    simp only [Category.assoc, l]
    rw [show ε ≫ fst (Δ[1] : SSet.{u + 1}) Δ[0] ≫ SSet.yonedaEquiv.symm el.edge =
      SSet.yonedaEquiv.symm el.edge by simp [ε], ← SSet.yonedaEquiv.apply_symm_apply el.edge,
      ← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv.apply_symm_apply]
    refine congrArg SSet.yonedaEquiv (congrArg (· ≫ _) ?_)
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_)
    refine SSet.stdSimplex.ext _ _ fun j => ?_
    have key : ∀ a : Fin 1, Fin.succAbove (1 : Fin 2) a = 0 := by decide
    exact (key _).symm
  obtain ⟨W, hW₃, hW₂, hW₁⟩ := exists_outerFamily τ ρ M hτρ hρ (by
    rw [hMx]
    exact (SSet.diagramVertex_homOfVertex_eq _).symm)
  -- the diagram moves along the outer part
  have hWI : ((ihom (outer : SSet.{u + 1})).obj (algebraPresheaves k)).IsInvertibleEdge
      (SSet.yonedaEquiv (ε ≫ flipHom W)) := by
    refine isInvertibleEdge_of_components (SSet.Edge.mk' _) fun q => ?_
    obtain ⟨y, rfl⟩ | ⟨y, rfl⟩ := vertex_outer q
    · rw [← SSet.pre_app_comp_evalAt, NatTrans.comp_app_apply, SSet.Edge.mk'_edge,
        ← SSet.yonedaEquiv_comp, Category.assoc, ← comp_flipHom, Category.assoc, hW₃, hδ₃,
        flipHom_comp_constFamilies, SSet.comp_const, SSet.yonedaEquiv_const_one]
      exact LocalizationExistence.isInvertibleEdge_app _
        ⟨(SSet.Edge.InvStruct.invStructId _).ofEq (SSet.Edge.id_edge _)⟩
    · rw [← SSet.pre_app_comp_evalAt, NatTrans.comp_app_apply, SSet.Edge.mk'_edge,
        ← SSet.yonedaEquiv_comp, Category.assoc, ← comp_flipHom, hW₁, flipHom_flipHom,
        ← Category.assoc, SSet.yonedaEquiv_comp]
      exact LocalizationExistence.isInvertibleEdge_app _
        (LocalizationExistence.isInvertibleEdge_app _ hMI)
  let r := (pre outer.ι).app (algebraPresheaves k)
  let w₀ := SSet.yonedaEquiv (flipHom (prismDiagram e))
  have hw : ((ihom (outer : SSet.{u + 1})).obj (algebraPresheaves k)).δ 1
      (SSet.yonedaEquiv (ε ≫ flipHom W)) = r.app _ w₀ := by
    rw [← SSet.yonedaEquiv_comp, ← SSet.stdSimplex.yonedaEquiv_δ_comp, ← comp_flipHom]
    refine congrArg SSet.yonedaEquiv ?_
    have hW₀ : W ≫ (pre (HomInitial.endMap 0 (Δ[0] : SSet.{u + 1}))).app _ =
        outer.ι ≫ prismDiagram e := by
      refine outer_hom_ext ?_ ?_ ?_
      · rw [reassoc_of% hW₃, reassoc_of% topOuter_ι, hτ₀]
      · rw [reassoc_of% hW₂, reassoc_of% sideOuter_ι, hρ₀]
      · rw [reassoc_of% hW₁, ← comp_flipHom, reassoc_of% rowOuter_ι, row_one_prismDiagram,
          ← Category.assoc, hM₀]
    rw [← hW₀, flipHom_comp_pre, ← hend 0]
    simp only [← Category.assoc]
    refine congrArg (fun t => (t ≫ ε) ≫ flipHom W) ?_
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_)
    refine SSet.stdSimplex.ext _ _ fun j => ?_
    have key : ∀ a : Fin 1, Fin.succAbove (1 : Fin 2) a = 0 := by decide
    exact key _
  obtain ⟨I'⟩ := hWI
  obtain ⟨w', eg, -, heg⟩ := (isIsofibration_pre (Y := algebraPresheaves k) outer.ι).2.2.2 w₀ _
    (SSet.Edge.mk _ hw rfl) ⟨I'.ofEq rfl⟩
  let G : (Δ[1] : SSet.{u + 1}) ⊗ Δ[0] ⟶ _ := fst _ _ ≫ SSet.yonedaEquiv.symm eg.edge
  have hG : outer.ι ≫ flipHom G = W := by
    refine flipHom_injective ?_
    rw [← flipHom_comp_pre, flipHom_flipHom]
    simp only [G, Category.assoc]
    rw [SSet.yonedaEquiv_symm_comp, heg]
    change fst _ _ ≫ SSet.yonedaEquiv.symm (SSet.yonedaEquiv (ε ≫ flipHom W)) = flipHom W
    rw [Equiv.symm_apply_apply, reassoc_of% hε]
  obtain ⟨E, hEm, hED⟩ := exists_family_of_prismDiagram (f := f) M (flipHom G)
    (by rw [← δ_three_topSimplex, ← topOuter_ι]
        simp only [Category.assoc, hG, hW₃, hδ₃])
    (by rw [← rowOuter_ι, Category.assoc, hG, hW₁])
  -- the two ends
  have hE₁ : IsRigid (HomInitial.endMap 1 _ ≫ E) := by
    rw [isRigid_iff_prismDiagram, prismDiagram_comp, hED, ← topOuter_ι, ← sideOuter_ι]
    simp only [Category.assoc, reassoc_of% hG, reassoc_of% hW₃, reassoc_of% hW₂]
    exact ⟨by rw [hτ₁]; simp only [Category.assoc], hρ₁⟩
  have hE₀ : HomInitial.endMap 0 _ ≫ E = e := by
    refine prismDiagram_ext ?_ ?_
    · rw [pairOf, Category.assoc]
      change _ ≫ pairOf E = _
      rw [hEm, hM₀]
    · rw [prismDiagram_comp, hED]
      refine flipHom_injective (SSet.yonedaEquiv.injective (Eq.trans ?_ eg.src_eq))
      rw [← comp_flipHom, flipHom_flipHom, ← hend 0]
      simp only [Category.assoc, G]
      rw [show ε ≫ fst (Δ[1] : SSet.{u + 1}) Δ[0] ≫ SSet.yonedaEquiv.symm eg.edge =
        SSet.yonedaEquiv.symm eg.edge by simp [ε], ← SSet.yonedaEquiv.apply_symm_apply eg.edge,
        ← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv.apply_symm_apply]
      refine congrArg SSet.yonedaEquiv (congrArg (· ≫ _) ?_)
      refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_)
      refine SSet.stdSimplex.ext _ _ fun j => ?_
      have key : ∀ a : Fin 1, Fin.succAbove (1 : Fin 2) a = 0 := by decide
      exact (key _).symm
  refine ⟨HomInitial.endMap 1 _ ≫ E, SSet.yonedaEquiv (ε ≫ E), hE₁, ?_⟩
  -- the edge between them
  have : SSet.Quasicategory (trianglesUnder f) := underObjects.quasicategory _ _
  obtain ⟨K⟩ := (underObjects.leftFibrations_base (squareZeroTriangle k)
    (SSet.diagramVertex (topTriangle f))).isInvertibleEdge_of_map
    (e := SSet.yonedaEquiv (ε ≫ E)) (by
      rw [← SSet.yonedaEquiv_comp, Category.assoc]
      change SSet.IsInvertibleEdge _ (SSet.yonedaEquiv (ε ≫ pairOf E))
      rwa [hEm])
  have hd : ∀ i : Fin 2, (trianglesUnder f).δ i (SSet.yonedaEquiv (ε ≫ E)) =
      SSet.yonedaEquiv (HomInitial.endMap (i.rev) (Δ[0] : SSet.{u + 1}) ≫ E) := fun i => by
    rw [← hend, Category.assoc, ← SSet.stdSimplex.yonedaEquiv_δ_comp]
    refine congrArg SSet.yonedaEquiv (congrArg (· ≫ ε ≫ E) ?_)
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_)
    refine SSet.stdSimplex.ext _ _ fun j => ?_
    have key : ∀ (i : Fin 2) (a : Fin 1), Fin.succAbove i a = i.rev := by decide
    exact key _ _
  have h₀ : (trianglesUnder f).δ 1 (SSet.yonedaEquiv (ε ≫ E)) = SSet.yonedaEquiv e :=
    (hd 1).trans (congrArg SSet.yonedaEquiv hE₀)
  exact ⟨h₀, hd 0, ⟨K⟩⟩

/-- **A rigid initial object.**  An initial object under the triangle whose comparison edge is
invertible gives a rigid initial object. -/
theorem exists_rigid_isStronglyInitial (e : (Δ[0] : SSet.{u + 1}) ⟶ trianglesUnder f)
    (he : IsStronglyInitial (SSet.yonedaEquiv e))
    (hβ : ((ihom (Δ[0] : SSet.{u + 1})).obj (algebraPresheaves k)).IsInvertibleEdge
      (SSet.yonedaEquiv (comparisonEdge ≫ prismDiagram e))) :
    ∃ d : (Δ[0] : SSet.{u + 1}) ⟶ trianglesUnder f,
      IsRigid d ∧ IsStronglyInitial (SSet.yonedaEquiv d) := by
  obtain ⟨d, E, hd, h₀, h₁, ⟨K⟩⟩ := exists_rigid_edge e hβ
  have : SSet.Quasicategory (trianglesUnder f) := underObjects.quasicategory _ _
  exact ⟨d, hd, (h₀ ▸ he : IsStronglyInitial ((trianglesUnder f).δ 1 E))
    |>.of_invStruct K |> fun h => h₁ ▸ h⟩

end DerivedGeometry.Cotangent
