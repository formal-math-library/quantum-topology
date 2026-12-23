import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.Coherent

/-!
# The systems whose Čech complexes push forward along the second projection

For opens `pos S` of the first factor indexed by finite sets of indices, monotonically on the
non-empty ones, a module on a product gives the system of its restrictions to the `pos S × _`,
modules on the second factor, with the zero module at the empty set.  Their alternating Čech
complexes compute the pushforward along the second projection.

## Main definitions

* `AlgebraicGeometry.GradedRingDiagram.sndSite`: opens and weights of the second factor as opens
  and weights of the product over an open of the first.
* `AlgebraicGeometry.GradedRingDiagram.sndSystem`: the system, exact at every set.
-/

open CategoryTheory Limits TensorProduct LaurentPolynomial LaurentCoaction

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P Q : Type} [Preorder P] [Preorder Q] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q}

/-- A function of the second factor has the same weight on the product. -/
theorem one_tmul_mem_piece {U : P} {V : Q} {b : Y.ring V} {i : ℤ} (hb : b ∈ Y.piece V i) :
    (show (X.prod Y).ring (U, V) from (1 : X.ring U) ⊗ₜ[ℂ] b) ∈
      (X.prod Y).piece (U, V) i := by
  refine (mem_piece _).2 ?_
  refine (prodCoaction_tmul (X := X) (Y := Y) (U := (U, V)) (one_mem_piece U) hb).trans ?_
  rw [zero_add]
  rfl

variable (X Y) in
/-- An open and weight of the second factor over an open of the first. -/
abbrev siteAt (U : P) (A : Y.Site) : (X.prod Y).Site := ⟨(U, A.pos), A.wt⟩

/-- The morphism given by a function of the second factor, with a change of the first. -/
def siteHom {U U' : P} (h : U ≤ U') {A B : Y.Site} (f : A ⟶ B) :
    siteAt X Y U A ⟶ siteAt X Y U' B :=
  ⟨(1 : X.ring U') ⊗ₜ[ℂ] f.1, one_tmul_mem_piece f.2.1, fun hn => by
    rw [f.2.2 fun h' => hn ⟨h, h'⟩]
    exact tmul_zero _ _⟩

theorem siteHom_comp {U U' U'' : P} (h : U ≤ U') (h' : U' ≤ U'') {A B D : Y.Site} (f : A ⟶ B)
    (g : B ⟶ D) :
    siteHom (X := X) h f ≫ siteHom h' g = siteHom (h.trans h') (f ≫ g) := by
  refine Subtype.ext ?_
  by_cases hBD : B.pos ≤ D.pos
  · refine (Site.compVal_eq (siteHom (X := X) h f).2.2 _ (show ((U', B.pos) : P × Q) ≤
      (U'', D.pos) from ⟨h', hBD⟩)).trans ?_
    show Algebra.TensorProduct.map (X.res h') (Y.res hBD) (1 ⊗ₜ[ℂ] f.1) * (1 ⊗ₜ[ℂ] g.1) =
      (1 : X.ring U'') ⊗ₜ[ℂ] Site.compVal A f.1 g.1
    rw [Algebra.TensorProduct.map_tmul, map_one]
    refine (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).trans ?_
    rw [one_mul, Site.compVal_eq f.2.2 _ hBD]
  · have hg : g = 0 := Subtype.ext (g.2.2 hBD)
    subst hg
    have h0 : siteHom (X := X) h' (0 : B ⟶ D) = 0 := Subtype.ext (tmul_zero _ _)
    rw [h0, comp_zero, comp_zero]
    exact (tmul_zero _ _).symm

theorem siteHom_id (U : P) (A : Y.Site) : siteHom (X := X) (le_refl U) (𝟙 A) = 𝟙 _ :=
  Subtype.ext Algebra.TensorProduct.one_def.symm

theorem siteHom_linear {U U' : P} (h : U ≤ U') {A B : Y.Site} (r : ℂ) (f g : A ⟶ B) :
    siteHom (X := X) h (r • f + g) = r • siteHom h f + siteHom h g :=
  Subtype.ext <| (tmul_add _ _ _).trans (congrArg (· + _) (tmul_smul _ _ _))

variable (X Y) in
/-- Opens and weights of the second factor over the open `U` of the first. -/
def sndSite (U : P) : Y.Site ⥤ (X.prod Y).Site where
  obj := siteAt X Y U
  map f := siteHom le_rfl f
  map_id := siteHom_id U
  map_comp f g := (siteHom_comp le_rfl le_rfl f g).symm

variable {ι : Type} (pos : Finset ι → P)
  (hpos : ∀ {S T : Finset ι}, S.Nonempty → S ⊆ T → pos S ≤ pos T)

/-- The value of the system of a module at a set, as a functor. -/
def sndValueFunctor (M : (X.prod Y).Modules) (S : Finset ι) : Y.Site ⥤ ModuleCat.{0} ℂ where
  obj A := ModuleCat.of ℂ (∀ _ : PLift S.Nonempty, M.obj.obj (siteAt X Y (pos S) A))
  map f := ModuleCat.ofHom
    (LinearMap.pi fun hS => (M.obj.map (siteHom le_rfl f)).hom ∘ₗ LinearMap.proj hS)
  map_id A := ModuleCat.hom_ext <| LinearMap.ext fun x => funext fun hS => by
    show M.obj.map (siteHom le_rfl (𝟙 A)) (x hS) = x hS
    rw [siteHom_id, M.obj.map_id]
    rfl
  map_comp f g := ModuleCat.hom_ext <| LinearMap.ext fun x => funext fun hS => by
    show M.obj.map (siteHom le_rfl (f ≫ g)) (x hS) =
      M.obj.map (siteHom le_rfl g) (M.obj.map (siteHom le_rfl f) (x hS))
    rw [← siteHom_comp le_rfl le_rfl, M.obj.map_comp]
    rfl

/-- The value of the system of a module at a set. -/
def sndObj (M : (X.prod Y).Modules) (S : Finset ι) : Y.Modules where
  obj := sndValueFunctor pos M S
  property A B r f g := ModuleCat.hom_ext <| LinearMap.ext fun x => funext fun hS => by
    show M.obj.map (siteHom le_rfl (r • f + g)) (x hS) =
      r • M.obj.map (siteHom le_rfl f) (x hS) + M.obj.map (siteHom le_rfl g) (x hS)
    rw [siteHom_linear, M.property]
    rfl

open scoped Classical in
/-- The transition maps. -/
def sndTrans (M : (X.prod Y).Modules) {S T : Finset ι} (h : S ⊆ T) :
    sndObj pos M S ⟶ sndObj pos M T :=
  ObjectProperty.homMk
    { app := fun A => ModuleCat.ofHom (LinearMap.pi fun _ =>
        if hS : S.Nonempty then
          (M.obj.map (siteHom (hpos hS h) (𝟙 A))).hom ∘ₗ LinearMap.proj ⟨hS⟩
        else 0)
      naturality := fun A B f => ModuleCat.hom_ext <| LinearMap.ext fun x => funext fun hT => by
        show (if hS : S.Nonempty then
            (M.obj.map (siteHom (hpos hS h) (𝟙 B))).hom ∘ₗ LinearMap.proj ⟨hS⟩ else 0)
            (fun hS => M.obj.map (siteHom le_rfl f) (x hS)) =
          M.obj.map (siteHom le_rfl f) ((if hS : S.Nonempty then
            (M.obj.map (siteHom (hpos hS h) (𝟙 A))).hom ∘ₗ LinearMap.proj ⟨hS⟩ else 0) x)
        split_ifs with hS
        · show M.obj.map _ (M.obj.map _ (x ⟨hS⟩)) = M.obj.map _ (M.obj.map _ (x ⟨hS⟩))
          rw [← ConcreteCategory.comp_apply, ← M.obj.map_comp, ← ConcreteCategory.comp_apply,
            ← M.obj.map_comp, siteHom_comp, siteHom_comp, Category.comp_id, Category.id_comp]
        · exact (map_zero _).symm }

variable {pos} in
/-- The component of a value of the system at a non-empty set. -/
def sndAt {M : (X.prod Y).Modules} {S : Finset ι} {A : Y.Site} (x : (sndObj pos M S).obj.obj A)
    (hS : S.Nonempty) : M.obj.obj (siteAt X Y (pos S) A) :=
  x ⟨hS⟩

variable {pos} in
theorem sndAt_ext {M : (X.prod Y).Modules} {S : Finset ι} {A : Y.Site}
    {x y : (sndObj pos M S).obj.obj A} (h : ∀ hS, sndAt x hS = sndAt y hS) : x = y :=
  funext fun hS => h hS.down

theorem sndTrans_apply (M : (X.prod Y).Modules) {S T : Finset ι} (h : S ⊆ T) (hS : S.Nonempty)
    (hT : T.Nonempty) (A : Y.Site) (x : (sndObj pos M S).obj.obj A) :
    sndAt ((sndTrans pos hpos M h).hom.app A x) hT =
      M.obj.map (siteHom (hpos hS h) (𝟙 A)) (sndAt x hS) := by
  simp [sndTrans, sndAt, hS]
  rfl

theorem sndTrans_apply_of_empty (M : (X.prod Y).Modules) {S T : Finset ι} (h : S ⊆ T)
    (hS : ¬S.Nonempty) (hT : T.Nonempty) (A : Y.Site) (x : (sndObj pos M S).obj.obj A) :
    sndAt ((sndTrans pos hpos M h).hom.app A x) hT = 0 := by
  simp [sndTrans, sndAt, hS]
  rfl

/-- The system of a module. -/
def sndSystemObj (M : (X.prod Y).Modules) : Finset ι ⥤ Y.Modules where
  obj := sndObj pos M
  map h := sndTrans pos hpos M (leOfHom h)
  map_id S := ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun A =>
    ModuleCat.hom_ext <| LinearMap.ext fun x => sndAt_ext fun hS => by
      refine (sndTrans_apply pos hpos M _ hS hS A x).trans ?_
      rw [siteHom_id, M.obj.map_id]
      rfl
  map_comp {S T W} h h' := ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun A =>
    ModuleCat.hom_ext <| LinearMap.ext fun x => sndAt_ext fun hW => by
      show sndAt ((sndTrans pos hpos M (leOfHom (h ≫ h'))).hom.app A x) hW =
        sndAt ((sndTrans pos hpos M (leOfHom h')).hom.app A
          ((sndTrans pos hpos M (leOfHom h)).hom.app A x)) hW
      by_cases hT : T.Nonempty
      · rw [sndTrans_apply pos hpos M (leOfHom h') hT hW]
        by_cases hS : S.Nonempty
        · rw [sndTrans_apply pos hpos M _ hS hW, sndTrans_apply pos hpos M _ hS hT,
            ← ConcreteCategory.comp_apply, ← M.obj.map_comp, siteHom_comp, Category.comp_id]
        · rw [sndTrans_apply_of_empty pos hpos M _ hS hW,
            sndTrans_apply_of_empty pos hpos M _ hS hT, map_zero]
      · have hS : ¬S.Nonempty := fun hS => hT (hS.mono (leOfHom h))
        rw [sndTrans_apply_of_empty pos hpos M _ hS hW,
          sndTrans_apply_of_empty pos hpos M _ hT hW]

/-- The map of values induced by a map of modules. -/
def sndMap {M N : (X.prod Y).Modules} (φ : M ⟶ N) (S : Finset ι) :
    sndObj pos M S ⟶ sndObj pos N S :=
  ObjectProperty.homMk
    { app := fun A => ModuleCat.ofHom (LinearMap.pi fun hS =>
        (φ.hom.app (siteAt X Y (pos S) A)).hom ∘ₗ LinearMap.proj hS)
      naturality := fun _ _ f => ModuleCat.hom_ext <| LinearMap.ext fun x => funext fun hS =>
        app_map φ (siteHom le_rfl f) (x hS) }

/-- **The system**, functorial in the module. -/
def sndSystem : (X.prod Y).Modules ⥤ Finset ι ⥤ Y.Modules where
  obj := sndSystemObj pos hpos
  map {M N} φ :=
    { app := sndMap pos φ
      naturality := fun S T h => ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun A =>
        ModuleCat.hom_ext <| LinearMap.ext fun x => sndAt_ext fun hT => by
          show φ.hom.app (siteAt X Y (pos T) A)
              (sndAt ((sndTrans pos hpos M (leOfHom h)).hom.app A x) hT) =
            sndAt ((sndTrans pos hpos N (leOfHom h)).hom.app A ((sndMap pos φ S).hom.app A x)) hT
          by_cases hS : S.Nonempty
          · erw [sndTrans_apply pos hpos M _ hS hT, sndTrans_apply pos hpos N _ hS hT]
            exact app_map φ _ (sndAt x hS)
          · erw [sndTrans_apply_of_empty pos hpos M _ hS hT,
              sndTrans_apply_of_empty pos hpos N _ hS hT, map_zero] }
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (sndSystem (X := X) (Y := Y) pos hpos).Additive where
  map_add := rfl

/-- A sequence of modules that is exact at every open and weight is exact. -/
theorem exact_of_evalAt {E : ShortComplex Y.Modules} (h : ∀ A, (E.map (evalAt A)).Exact) :
    E.Exact := by
  have : PreservesFiniteLimits (Linear.IsLinearCopresheaf ℂ Y.Site).ι :=
    ⟨fun _ _ _ => inferInstance⟩
  have : PreservesFiniteColimits (Linear.IsLinearCopresheaf ℂ Y.Site).ι :=
    ⟨fun _ _ _ => inferInstance⟩
  refine (ShortComplex.exact_map_iff_of_faithful E (Linear.IsLinearCopresheaf ℂ Y.Site).ι).1 ?_
  rw [ShortComplex.exact_iff_isZero_homology]
  refine Functor.isZero _ fun A => ?_
  exact ((ShortComplex.exact_iff_isZero_homology _).1 (h A)).of_iso
    (ShortComplex.mapHomologyIso _ ((evaluation Y.Site (ModuleCat.{0} ℂ)).obj A)).symm

/-- The system is exact at every set. -/
theorem exact_map_sndSystem_app (S : Finset ι) (E : ShortComplex (X.prod Y).Modules)
    (hE : E.Exact) :
    (E.map (sndSystem (X := X) (Y := Y) pos hpos ⋙
      (evaluation (Finset ι) Y.Modules).obj S)).Exact :=
  exact_of_evalAt fun A => by
    rw [ShortComplex.moduleCat_exact_iff]
    intro y hy
    have h (hS : PLift S.Nonempty) :=
      exists_of_exact hE (siteAt X Y (pos S) A) (y hS) (congrFun hy hS)
    choose x hx using h
    exact ⟨x, funext hx⟩

instance (S : Finset ι) : PreservesFiniteLimits (sndSystem (X := X) (Y := Y) pos hpos ⋙
    (evaluation (Finset ι) Y.Modules).obj S) := by
  have := ((Functor.exact_tfae (sndSystem (X := X) (Y := Y) pos hpos ⋙
    (evaluation (Finset ι) Y.Modules).obj S)).out 1 3).mp
      (exact_map_sndSystem_app pos hpos S)
  exact this.1

instance (S : Finset ι) : PreservesFiniteColimits (sndSystem (X := X) (Y := Y) pos hpos ⋙
    (evaluation (Finset ι) Y.Modules).obj S) := by
  have := ((Functor.exact_tfae (sndSystem (X := X) (Y := Y) pos hpos ⋙
    (evaluation (Finset ι) Y.Modules).obj S)).out 1 3).mp
      (exact_map_sndSystem_app pos hpos S)
  exact this.2

end AlgebraicGeometry.GradedRingDiagram
