/-
The thickening of modules given by a closed morphism with a principal kernel.
-/
import Canon.Lemmas.Algebra.Homology.DerivedCategory.SquareZero.Thickening
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.GlobalAction
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PullTensorDirectImage

/-!
# The thickening of modules of a principal closed morphism

Let surjections of the functions of `W` on those of `A`, on the same opens, have as kernels the
multiples of a function `η` of weight `m`.  Then the modules of `W` are a square-zero thickening of
those of `A`: the inclusion is the direct image, reduction divides by the multiples of `η`, and
the twists are by `m`.

## Main definitions and results

* `AlgebraicGeometry.GradedRingDiagram.IsPrincipalThickening`
* `IsPrincipalThickening.moduleThickening`, `IsPrincipalThickening.isFlat_of_exists_eq`
-/

open CategoryTheory CategoryTheory.Linear CategoryTheory.Limits LaurentCoaction LaurentPolynomial

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P : Type} [Preorder P] {W A : GradedRingDiagram P}

/-- Direct images commute with twists. -/
def Comorphism.twistImage {Q : Type} [Preorder Q] {W : GradedRingDiagram P}
    {X : GradedRingDiagram Q} (ρ : Comorphism W X) (m : ℤ) :
    ρ.directImage ⋙ W.twist m ≅ X.twist m ⋙ ρ.directImage :=
  NatIso.ofComponents
    (fun N => ObjectProperty.isoMk _ (NatIso.ofComponents (fun B => Iso.refl _) fun {B B'} f => by
      show N.obj.map (ρ.siteFunctor.map ((Site.shiftWeight m).map f)) ≫ 𝟙 _ =
        𝟙 _ ≫ N.obj.map ((Site.shiftWeight m).map (ρ.siteFunctor.map f))
      rw [Category.comp_id, Category.id_comp, ρ.siteFunctor_map_shiftWeight m f]
      rfl))
    fun _ => rfl

/-- Surjections of functions on the same opens whose kernels are the multiples of a function `η`
of weight `m`, compatible with restriction. -/
structure IsPrincipalThickening (app : ∀ U, W.ring U →ₐ[ℂ] A.ring U) (η : ∀ U, W.ring U)
    (m : ℤ) : Prop where
  natural : ∀ {U V : P} (h : U ≤ V) (f : W.ring U), A.res h (app U f) = app V (W.res h f)
  app_mem_piece : ∀ {U : P} {f : W.ring U} {d : ℤ}, f ∈ W.piece U d → app U f ∈ A.piece U d
  mem_piece : ∀ U, η U ∈ W.piece U m
  res_eta : ∀ {U V : P} (h : U ≤ V), W.res h (η U) = η V
  surjective : ∀ U, Function.Surjective (app U)
  app_eq_zero_iff : ∀ U (f : W.ring U), app U f = 0 ↔ ∃ g, g * η U = f

namespace IsPrincipalThickening

variable {app : ∀ U, W.ring U →ₐ[ℂ] A.ring U} {η : ∀ U, W.ring U} {m : ℤ}
  (hη : IsPrincipalThickening app η m)

include hη

/-- The affine morphism. -/
def comorphism : Comorphism W A where
  base U := U
  base_monotone := monotone_id
  app := app
  natural h f := hη.natural h f
  app_mem_piece hf := hη.app_mem_piece hf

theorem full_siteFunctor_comorphism : hη.comorphism.siteFunctor.Full :=
  hη.comorphism.full_siteFunctor hη.surjective fun _ _ h => h

/-- An open and weight of `A`, as one of `W`. -/
abbrev lower (B : A.Site) : W.Site := ⟨B.pos, B.wt⟩

/-- A morphism with given reduction. -/
def liftHom {B B' : A.Site} (g : B ⟶ B') : lower (W := W) B ⟶ lower B' :=
  (hη.full_siteFunctor_comorphism.map_surjective (X := lower (W := W) B) (Y := lower B') g).choose

theorem map_liftHom {B B' : A.Site} (g : B ⟶ B') :
    hη.comorphism.siteFunctor.map (hη.liftHom g) = g :=
  (hη.full_siteFunctor_comorphism.map_surjective (X := lower (W := W) B) (Y := lower B')
    g).choose_spec

/-- Multiplication by `η` to an open and weight. -/
abbrev actHom (B : W.Site) : (Site.shiftWeight m).obj B ⟶ B :=
  globalMulHom η hη.mem_piece B

theorem actHom_coe (B : W.Site) : (hη.actHom B).1 = η B.pos := rfl

theorem shiftWeight_map_actHom {B B' : W.Site} (g : B ⟶ B') :
    (Site.shiftWeight m).map g ≫ hη.actHom B' = hη.actHom B ≫ g :=
  shiftWeight_map_globalMulHom η hη.mem_piece hη.res_eta g

/-- A morphism reducing to zero factors through multiplication by `η`. -/
theorem exists_comp_actHom {B B' : W.Site} (f : B ⟶ B')
    (hf : hη.comorphism.siteFunctor.map f = 0) :
    ∃ g : B ⟶ (Site.shiftWeight m).obj B', g ≫ hη.actHom B' = f := by
  by_cases h : B.pos ≤ B'.pos
  · obtain ⟨g, hg⟩ := (hη.app_eq_zero_iff B'.pos f.1).1 (congrArg Subtype.val hf)
    refine ⟨Site.homMk h (coeff_mem_piece (W.isCoaction B'.pos) g (B'.wt - m - B.wt)),
      Subtype.ext ?_⟩
    rw [Site.comp_coe]
    refine (Site.compVal_eq (fun hn => absurd h hn) _ le_rfl).trans ?_
    show W.res le_rfl ((W.coaction B'.pos g).coeff (B'.wt - m - B.wt)) * η B'.pos = f.1
    rw [W.res_self, mul_comm, show B'.wt - m - B.wt = B'.wt - B.wt - m by ring,
      ← coeff_coaction_mul (hη.mem_piece B'.pos), mul_comm, hg,
      (LaurentCoaction.mem_piece _).1 f.2.1, coeff_C_mul_T, if_pos rfl]
  · exact ⟨0, by rw [show f = 0 from Subtype.ext (f.2.2 h), zero_comp]⟩

/-! ### Reduction -/

/-- The multiples of `η` among the sections. -/
def actRange (M : W.Modules) (B : W.Site) : Submodule ℂ (M.obj.obj B) :=
  LinearMap.range (M.obj.map (hη.actHom B)).hom

theorem map_mem_actRange (M : W.Modules) {B B' : W.Site} (f : B ⟶ B') {x : M.obj.obj B}
    (hx : x ∈ hη.actRange M B) : M.obj.map f x ∈ hη.actRange M B' := by
  obtain ⟨y, rfl⟩ := hx
  refine ⟨M.obj.map ((Site.shiftWeight m).map f) y, ?_⟩
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← M.obj.map_comp,
    ← M.obj.map_comp, hη.shiftWeight_map_actHom]

/-- Morphisms with one reduction act alike modulo the multiples of `η`. -/
theorem mk_map_eq (M : W.Modules) {B B' : W.Site} {f f' : B ⟶ B'}
    (h : hη.comorphism.siteFunctor.map f = hη.comorphism.siteFunctor.map f') (x : M.obj.obj B) :
    (hη.actRange M B').mkQ (M.obj.map f x) = (hη.actRange M B').mkQ (M.obj.map f' x) := by
  obtain ⟨g, hg⟩ := hη.exists_comp_actHom (f - f') (by rw [Functor.map_sub, h, sub_self])
  refine (Submodule.Quotient.eq _).2 ⟨M.obj.map g x, ?_⟩
  have hf : M.obj.map (f' + g ≫ hη.actHom B') x = M.obj.map f' x +
      M.obj.map (g ≫ hη.actHom B') x := by
    have := M.property (1 : ℂ) f' (g ≫ hη.actHom B')
    rw [one_smul, one_smul] at this
    rw [this]
    rfl
  rw [show f' + g ≫ hη.actHom B' = f by rw [hg]; abel, M.obj.map_comp] at hf
  rw [hf]
  exact (add_sub_cancel_left _ _).symm

/-- The sections modulo the multiples of `η`, as a module on `A`. -/
def redObj (M : W.Modules) : A.Modules where
  obj :=
    { obj := fun B => ModuleCat.of ℂ (M.obj.obj (lower B) ⧸ hη.actRange M (lower B))
      map := fun {B B'} g => ModuleCat.ofHom (Submodule.mapQ _ _ (M.obj.map (hη.liftHom g)).hom
        fun _ hx => hη.map_mem_actRange M _ hx)
      map_id := fun B => ModuleCat.hom_ext <| Submodule.linearMap_qext _ <|
        LinearMap.ext fun x => by
        refine (hη.mk_map_eq M (f' := 𝟙 _) ?_ x).trans ?_
        · exact (hη.map_liftHom (𝟙 B)).trans
            (hη.comorphism.siteFunctor.map_id (lower (W := W) B)).symm
        · rw [M.obj.map_id]
          rfl
      map_comp := fun {B B' B''} g g' => ModuleCat.hom_ext <| Submodule.linearMap_qext _ <|
        LinearMap.ext fun x => by
          refine (hη.mk_map_eq M (f' := hη.liftHom g ≫ hη.liftHom g') ?_ x).trans ?_
          · rw [hη.map_liftHom, Functor.map_comp, hη.map_liftHom, hη.map_liftHom]
            rfl
          · rw [M.obj.map_comp]
            rfl }
  property := fun B B' r g g' => ModuleCat.hom_ext <| Submodule.linearMap_qext _ <|
    LinearMap.ext fun x => by
      refine (hη.mk_map_eq M (f' := r • hη.liftHom g + hη.liftHom g') ?_ x).trans ?_
      · rw [hη.map_liftHom, Functor.map_add, Functor.map_smul, hη.map_liftHom, hη.map_liftHom]
        rfl
      · rw [M.property r]
        rfl

/-- Maps of modules keep the multiples of `η`. -/
theorem app_mem_actRange {M N : W.Modules} (φ : M ⟶ N) {B : W.Site} {x : M.obj.obj B}
    (hx : x ∈ hη.actRange M B) : φ.hom.app B x ∈ hη.actRange N B := by
  obtain ⟨y, rfl⟩ := hx
  exact ⟨φ.hom.app _ y, (ConcreteCategory.congr_hom (φ.hom.naturality (hη.actHom B)) y).symm⟩

/-- **Reduction**. -/
def redFunctor : W.Modules ⥤ A.Modules where
  obj := hη.redObj
  map {_ N} φ := ObjectProperty.homMk
    { app := fun B => ModuleCat.ofHom (Submodule.mapQ _ _ (φ.hom.app (lower B)).hom
        fun _ hx => hη.app_mem_actRange φ hx)
      naturality := fun _ _ g => ModuleCat.hom_ext <| Submodule.linearMap_qext _ <|
        LinearMap.ext fun x => congrArg (hη.actRange N _).mkQ
          (ConcreteCategory.congr_hom (φ.hom.naturality (hη.liftHom g)) x) }
  map_id _ := ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun _ =>
    ModuleCat.hom_ext <| Submodule.linearMap_qext _ rfl
  map_comp _ _ := ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun _ =>
    ModuleCat.hom_ext <| Submodule.linearMap_qext _ rfl

theorem additive_redFunctor : hη.redFunctor.Additive where
  map_add := ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun _ =>
    ModuleCat.hom_ext <| Submodule.linearMap_qext _ rfl

/-- Dividing out the multiples of `η`. -/
def redUnit : 𝟭 W.Modules ⟶ hη.redFunctor ⋙ hη.comorphism.directImage where
  app M := ObjectProperty.homMk
    { app := fun B => ModuleCat.ofHom (hη.actRange M B).mkQ
      naturality := fun _ _ f => ModuleCat.hom_ext <| LinearMap.ext fun x =>
        hη.mk_map_eq M (hη.map_liftHom (hη.comorphism.siteFunctor.map f)).symm x }
  naturality M N φ := rfl

/-- Multiplication by `η`. -/
abbrev actNatTrans : W.twist m ⟶ 𝟭 W.Modules :=
  mulTwist η hη.mem_piece hη.res_eta

theorem faithful_directImage : hη.comorphism.directImage.Faithful where
  map_injective {N N'} φ ψ h := ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun B =>
    congrArg (fun t => t.hom.app (lower (W := W) B)) h

theorem full_directImage : hη.comorphism.directImage.Full where
  map_surjective {N N'} φ := ⟨ObjectProperty.homMk
    { app := fun B => φ.hom.app (lower B)
      naturality := fun B B' g => by
        have h := φ.hom.naturality (hη.liftHom g)
        change N.obj.map (hη.comorphism.siteFunctor.map (hη.liftHom g)) ≫ _ =
          _ ≫ N'.obj.map (hη.comorphism.siteFunctor.map (hη.liftHom g)) at h
        rwa [hη.map_liftHom] at h },
    ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun _ => rfl⟩

theorem actNatTrans_directImage (N : A.Modules) :
    hη.actNatTrans.app (hη.comorphism.directImage.obj N) = 0 := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun B => ?_))
  show N.obj.map (hη.comorphism.siteFunctor.map (hη.actHom B)) = 0
  rw [show hη.comorphism.siteFunctor.map (hη.actHom B) = 0 from Subtype.ext
    ((hη.app_eq_zero_iff _ _).2 ⟨1, one_mul _⟩)]
  have h := N.property (1 : ℂ) (0 : hη.comorphism.siteFunctor.obj ((Site.shiftWeight m).obj B) ⟶
    hη.comorphism.siteFunctor.obj B) 0
  rw [one_smul, one_smul, add_zero] at h
  exact left_eq_add.1 h

theorem actNatTrans_redUnit (M : W.Modules) :
    hη.actNatTrans.app M ≫ hη.redUnit.app M = 0 :=
  ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun _ => ModuleCat.hom_ext <|
    LinearMap.ext fun x => (Submodule.Quotient.mk_eq_zero _).2 ⟨x, rfl⟩

theorem epi_redUnit (M : W.Modules) : Epi (hη.redUnit.app M) where
  left_cancellation φ ψ h := ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun B =>
    ModuleCat.hom_ext <| Submodule.linearMap_qext _ <| LinearMap.ext fun x =>
      ConcreteCategory.congr_hom (congrArg (fun t => t.hom.app B) h) x

theorem exact_act_redUnit (M : W.Modules) :
    (ShortComplex.mk (hη.actNatTrans.app M) (hη.redUnit.app M)
      (hη.actNatTrans_redUnit M)).Exact := by
  have : Epi (hη.redUnit.app M) := hη.epi_redUnit M
  refine ShortComplex.exact_of_g_is_cokernel _
    (CokernelCofork.IsColimit.ofπ' _ _ fun {Z} φ hφ => ?_)
  have hle (B : W.Site) : hη.actRange M B ≤ LinearMap.ker (φ.hom.app B).hom := by
    rintro _ ⟨y, rfl⟩
    exact ConcreteCategory.congr_hom (congrArg (fun t => t.hom.app B) hφ) y
  exact ⟨ObjectProperty.homMk
    { app := fun B => ModuleCat.ofHom ((hη.actRange M B).liftQ _ (hle B))
      naturality := fun B B' f => ModuleCat.hom_ext <| Submodule.linearMap_qext _ <|
        LinearMap.ext fun x => by
          refine Eq.trans (congrArg ((hη.actRange M B').liftQ _ (hle B'))
            (hη.mk_map_eq M (hη.map_liftHom (hη.comorphism.siteFunctor.map f)) x)) ?_
          exact ConcreteCategory.congr_hom (φ.hom.naturality f) x },
    ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun B => ModuleCat.hom_ext <|
      LinearMap.ext fun x => rfl⟩

/-- **The square-zero thickening of modules.** -/
def moduleThickening : SquareZeroThickening A.Modules W.Modules :=
  have := hη.additive_redFunctor
  have : hη.comorphism.directImage.Full := hη.full_directImage
  have : hη.comorphism.directImage.Faithful := hη.faithful_directImage
  { i := hη.comorphism.directImage
    red := hη.redFunctor
    T := A.twist m
    T' := W.twist m
    unit := hη.redUnit
    ε := hη.actNatTrans
    twistIso := hη.comorphism.twistImage m
    ε_i := hη.actNatTrans_directImage
    zero := hη.actNatTrans_redUnit
    exact := hη.exact_act_redUnit
    epi_unit := hη.epi_redUnit }

/-- A module whose sections killed by `η` are multiples of `η` is flat. -/
theorem isFlat_of_exists_eq {M : W.Modules}
    (h : ∀ (B : W.Site) (x : M.obj.obj ((Site.shiftWeight m).obj B)),
      M.obj.map (hη.actHom B) x = 0 → x ∈ hη.actRange M ((Site.shiftWeight m).obj B)) :
    hη.moduleThickening.IsFlat M := fun {_} z hz =>
  ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun B => ModuleCat.hom_ext <|
    LinearMap.ext fun x => (Submodule.Quotient.mk_eq_zero _).2
      (h B (z.hom.app B x) (ConcreteCategory.congr_hom (congrArg (fun t => t.hom.app B) hz) x))

end IsPrincipalThickening

end AlgebraicGeometry.GradedRingDiagram

end
