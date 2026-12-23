import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.Small
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Sites.EpiMono

/-!
# Sums over the elements of a presheaf

Let `W` be a functor to sets, and let `G` be a functor on its category of elements. The sums of the
values of `G` over the elements of `W` form a functor on the source of `W`, the left Kan extension.
If `W` is a presheaf on a site and `G` comes from a sheaf of modules on another site, then this
gives an exact functor of sheaves, as soon as coverings lift.

## Main definitions

* `CategoryTheory.CategoryOfElements.sum W H`: the functor of the sums.
* `CategoryTheory.CategoryOfElements.foldTrans W H`: the map from the sums of copies of the values
  of a functor on the source of `W` to this functor.
* `CategoryTheory.CategoryOfElements.sumSheaf J K R τ`: the functor of sheaves of modules.

## Main result

* `CategoryTheory.CategoryOfElements.preservesFiniteColimits_sumSheaf`
-/

universe w v u v' u'

open CategoryTheory Limits Opposite

noncomputable section

namespace CategoryTheory.CategoryOfElements

section

variable {E : Type u} [Category.{v} E] {W : E ⥤ Type w} {H : Type u'} [Category.{v'} H]

/-- The morphism from an element to its image. -/
abbrev toImage {X Y : E} (f : X ⟶ Y) (x : W.obj X) :
    W.elementsMk X x ⟶ W.elementsMk Y (W.map f x) :=
  homMk _ _ f rfl

variable [∀ e, HasColimitsOfShape (Discrete (W.obj e)) H]

/-- The inclusion of the summand at the image of `x`, in two ways. -/
theorem map_comp_sigma_ι (G : W.Elements ⥤ H) {X Y : E} (f : X ⟶ Y) (x : W.obj X) {y : W.obj Y}
    (h : W.map f x = y) :
    G.map (homMk (W.elementsMk X x) (W.elementsMk Y y) f h) ≫
      Sigma.ι (fun y ↦ G.obj (W.elementsMk Y y)) y =
        G.map (toImage f x) ≫ Sigma.ι (fun y ↦ G.obj (W.elementsMk Y y)) (W.map f x) := by
  subst h
  rfl

variable (W H)

/-- The sums of the values of a functor over the elements of `W`. -/
def sum : (W.Elements ⥤ H) ⥤ E ⥤ H where
  obj G :=
    { obj e := ∐ fun x ↦ G.obj (W.elementsMk e x)
      map f := Sigma.map' (W.map f) fun x ↦ G.map (toImage f x)
      map_id e := Sigma.hom_ext _ _ fun x ↦ by
        rw [Sigma.ι_comp_map', Category.comp_id]
        exact (map_comp_sigma_ι G (𝟙 e) x (𝟙 (W.elementsMk e x) : _ ⟶ _).2).symm.trans
          ((congrArg (· ≫ _) (G.map_id _)).trans (Category.id_comp _))
      map_comp f g := Sigma.hom_ext _ _ fun x ↦ by
        rw [Sigma.ι_comp_map', Sigma.ι_comp_map'_assoc, Sigma.ι_comp_map', ← G.map_comp_assoc]
        exact (map_comp_sigma_ι G (f ≫ g) x (toImage f x ≫ toImage g (W.map f x)).2).symm }
  map α := { app e := Limits.Sigma.map fun x ↦ α.app _ }

variable {W H} (G : W.Elements ⥤ H) {G' : W.Elements ⥤ H}

/-- The summand of an element. -/
def ι {e : E} (x : W.obj e) : G.obj (W.elementsMk e x) ⟶ ((sum W H).obj G).obj e :=
  Sigma.ι (fun x ↦ G.obj (W.elementsMk e x)) x

variable {G} in
theorem sum_hom_ext {e : E} {X : H} {f g : ((sum W H).obj G).obj e ⟶ X}
    (h : ∀ x, ι G x ≫ f = ι G x ≫ g) : f = g :=
  Sigma.hom_ext _ _ h

/-- A map of the sum takes the summand at `x` to the summand at its image. -/
@[reassoc]
theorem ι_sum_obj_map {X Y : E} (f : X ⟶ Y) (x : W.obj X) {y : W.obj Y} (h : W.map f x = y) :
    ι G x ≫ ((sum W H).obj G).map f =
      G.map (homMk (W.elementsMk X x) (W.elementsMk Y y) f h) ≫ ι G y :=
  (Sigma.ι_comp_map' (g := fun y ↦ G.obj (W.elementsMk Y y)) (W.map f)
    (fun x ↦ G.map (toImage f x)) x).trans (map_comp_sigma_ι G f x h).symm

/-- A natural transformation acts on each summand of the sum. -/
@[reassoc (attr := simp)]
theorem ι_sum_map_app (α : G ⟶ G') {e : E} (x : W.obj e) :
    ι G x ≫ ((sum W H).map α).app e = α.app (W.elementsMk e x) ≫ ι G' x :=
  Sigma.ι_map (fun x ↦ α.app (W.elementsMk e x)) x

/-- The map from the sum of copies of an object to the object. -/
def fold (N : E ⥤ H) (e : E) : ((sum W H).obj (π W ⋙ N)).obj e ⟶ N.obj e :=
  Sigma.desc fun _ ↦ 𝟙 (N.obj e)

/-- The map from a sum of copies of an object is the identity on each copy. -/
@[reassoc (attr := simp)]
theorem ι_fold (N : E ⥤ H) {e : E} (x : W.obj e) : ι (π W ⋙ N) x ≫ fold N e = 𝟙 (N.obj e) :=
  Sigma.ι_desc (fun _ ↦ 𝟙 (N.obj e)) x

variable (W H) in
/-- The map from the sums of copies of the values of a functor to the functor. -/
def foldTrans : (Functor.whiskeringLeft _ _ H).obj (π W) ⋙ sum W H ⟶ 𝟭 _ where
  app N :=
    { app e := fold N e
      naturality _ _ f := sum_hom_ext fun x ↦
        (ι_sum_obj_map_assoc (π W ⋙ N) f x rfl _).trans ((congrArg (N.map f ≫ ·)
          (ι_fold N (W.map f x))).trans
            ((Category.comp_id _).trans ((ι_fold_assoc N x _).trans (Category.id_comp _)).symm)) }
  naturality N N' f := NatTrans.ext (funext fun e ↦ sum_hom_ext fun x ↦
    (ι_sum_map_app_assoc (π W ⋙ N) (Functor.whiskerLeft (π W) f) x _).trans
      ((congrArg (f.app e ≫ ·) (ι_fold N' x)).trans
        ((Category.comp_id _).trans ((ι_fold_assoc N x _).trans (Category.id_comp _)).symm)))

instance [∀ e, Nonempty (W.obj e)] (N : E ⥤ H) : Epi ((foldTrans W H).app N) :=
  have (e : E) : Epi (((foldTrans W H).app N).app e) :=
    (⟨_, ι_fold N (Classical.arbitrary (W.obj e))⟩ : SplitEpi (fold N e)).epi
  NatTrans.epi_of_epi_app _

instance [Preadditive H] : (sum W H).Additive where
  map_add := NatTrans.ext (funext fun e ↦ sum_hom_ext fun x ↦ by simp)

instance [HasFiniteLimits H] [∀ e, HasExactColimitsOfShape (Discrete (W.obj e)) H] :
    PreservesFiniteLimits (sum W H) :=
  preservesFiniteLimits_of_evaluation _ fun e ↦
    let i (G : W.Elements ⥤ H) : colimit (Discrete.functor (fun x ↦ W.elementsMk e x) ⋙ G) ≅
        ((sum W H).obj G).obj e :=
      HasColimit.isoOfNatIso (Discrete.natIso fun _ ↦ Iso.refl _)
    have hi (G : W.Elements ⥤ H) (x : W.obj e) : colimit.ι _ ⟨x⟩ ≫ (i G).hom = ι G x :=
      (HasColimit.isoOfNatIso_ι_hom _ _).trans (Category.id_comp _)
    preservesFiniteLimits_of_natIso (F := (Functor.whiskeringLeft _ _ _).obj
      (Discrete.functor fun x ↦ W.elementsMk e x) ⋙ colim) (NatIso.ofComponents i fun α ↦ by
          refine colimit.hom_ext fun ⟨x⟩ ↦ (ι_colimMap_assoc _ _ _).trans ?_
          exact (congrArg (_ ≫ ·) (hi _ x)).trans ((ι_sum_map_app _ α x).symm.trans
            ((congrArg (· ≫ _) (hi _ x).symm).trans (Category.assoc _ _ _))))

end

section

variable {E : Type u} [Category.{v} E] {W : E ⥤ Type w} {R : Type u'} [Ring R]

/-- The summands generate the sum. -/
theorem sum_induction {G : W.Elements ⥤ ModuleCat.{w} R} {e : E}
    {p : ((sum W (ModuleCat.{w} R)).obj G).obj e → Prop} (zero : p 0)
    (add : ∀ s t, p s → p t → p (s + t)) (ι : ∀ x t, p (ι G x t)) (s) : p s := by
  let S := ⨆ x, LinearMap.range (CategoryOfElements.ι G (e := e) x).hom
  have h : ModuleCat.ofHom S.mkQ = 0 := sum_hom_ext fun x ↦ ModuleCat.hom_ext (LinearMap.ext
    fun t ↦ (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_iSup_of_mem x ⟨t, rfl⟩))
  refine Submodule.iSup_induction _ (motive := p) ((Submodule.Quotient.mk_eq_zero S).1 congr($h s))
    ?_ zero add
  rintro x _ ⟨t, rfl⟩
  exact ι x t

end

section Sheaf

variable {C M : Type 1} [Category.{0} C] [Category.{0} M] [EssentiallySmall.{0} C]
  (J : GrothendieckTopology C) (K : GrothendieckTopology M) (R : Type) [CommRing R]
  {W : Cᵒᵖ ⥤ Type} (τ : W.Elements ⥤ Mᵒᵖ)

/-- The sheaf of the sums of the sections over the elements of a presheaf. -/
def sumSheaf : Sheaf K (ModuleCat.{0} R) ⥤ Sheaf J (ModuleCat.{0} R) :=
  sheafToPresheaf K _ ⋙ ((Functor.whiskeringLeft _ _ _).obj τ ⋙ sum W _) ⋙ presheafToSheaf J _

instance : (sumSheaf J K R τ).Additive :=
  inferInstanceAs (sheafToPresheaf K _ ⋙ ((Functor.whiskeringLeft _ _ _).obj τ ⋙
    sum W (ModuleCat.{0} R)) ⋙ presheafToSheaf J _).Additive

instance : PreservesFiniteLimits (sumSheaf J K R τ) :=
  inferInstanceAs (PreservesFiniteLimits (sheafToPresheaf K _ ⋙
    ((Functor.whiskeringLeft _ _ _).obj τ ⋙ sum W (ModuleCat.{0} R)) ⋙ presheafToSheaf J _))

variable {J K R τ} (hτ : ∀ (c : C) (x : W.obj (op c)), ∀ T ∈ K (τ.obj (W.elementsMk _ x)).unop,
  ∃ S ∈ J c, ∀ ⦃d : C⦄ (u : d ⟶ c), S u → T (τ.map (toImage u.op x)).unop)

include hτ

omit [EssentiallySmall.{0} C] in
/-- The sums of a locally surjective map are locally surjective, if coverings lift. -/
theorem isLocallySurjective_sum_map {N N' : Mᵒᵖ ⥤ ModuleCat.{0} R} (φ : N ⟶ N')
    [Presheaf.IsLocallySurjective K φ] :
    Presheaf.IsLocallySurjective J ((sum W _).map (Functor.whiskerLeft τ φ)) where
  imageSieve_mem {c} s := by
    induction s using sum_induction with
    | zero => exact J.superset_covering (fun d u _ ↦ ⟨0, by simp⟩) (J.top_mem c)
    | add s t hs ht =>
      refine J.superset_covering (fun d u h ↦ ?_) (J.intersection_covering hs ht)
      obtain ⟨⟨a, ha⟩, b, hb⟩ := h
      exact ⟨a + b, by simp [ha, hb]⟩
    | ι x t =>
      obtain ⟨S, hS, h⟩ := hτ c x _ (Presheaf.imageSieve_mem K φ t)
      refine J.superset_covering (fun d u hu ↦ ?_) hS
      obtain ⟨t', ht'⟩ := h u hu
      have h₁ := congr($(ι_sum_map_app (τ ⋙ N) (Functor.whiskerLeft τ φ) (W.map u.op x)) t')
      have h₂ := congr($(ι_sum_obj_map (τ ⋙ N') u.op x rfl) t)
      exact ⟨ι (τ ⋙ N) _ t', h₁.trans ((congrArg (ι (τ ⋙ N') _) ht').trans h₂.symm)⟩

/-- The functor of the sums of sections is exact, if coverings lift. -/
theorem preservesFiniteColimits_sumSheaf [EssentiallySmall.{0} M] :
    PreservesFiniteColimits (sumSheaf J K R τ) := by
  have : J.WEqualsLocallyBijective (ModuleCat.{0} R) := .ofEssentiallySmall _
  have : K.WEqualsLocallyBijective (ModuleCat.{0} R) := .ofEssentiallySmall _
  refine (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi _).2 fun S hS ↦
    ⟨((Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono _).1 inferInstance _ hS).1, ?_⟩
  have := hS.epi_g
  have : Presheaf.IsLocallySurjective K S.g.hom :=
    (Sheaf.isLocallySurjective_iff_epi' _ S.g).2 inferInstance
  exact (Sheaf.isLocallySurjective_iff_epi' _ _).1
    ((Presheaf.isLocallySurjective_presheafToSheaf_map_iff J _).2
      (isLocallySurjective_sum_map hτ S.g.hom))

end Sheaf

end CategoryTheory.CategoryOfElements
