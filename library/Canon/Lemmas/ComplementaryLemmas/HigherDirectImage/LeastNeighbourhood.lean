import Canon.Lemmas.ComplementaryLemmas.HigherDirectImage.Open
import Canon.Lemmas.ClassicalLanglands.Acyclic.Splitting

/-!
# Sheaves at points with a least neighbourhood

If a point has a least neighbourhood, then the stalks of sheaves at it are the sections over this
neighbourhood. The stalks of higher direct images are then cohomology groups of an open set, and the
first one is seen on a cover by two open sets.

## Main results

* `ComplementaryLemmas.pushforwardIsoSections`: the stalk of a direct image at such a point.
* `ComplementaryLemmas.exists_resSection_sub_eq`: if the first cohomology over `V ∪ W` vanishes, then every
  section over `V ∩ W` is a difference of sections over `V` and over `W`.
-/

universe u

open CategoryTheory Limits Opposite TopologicalSpace Topology TopCat.Sheaf TopCat.Sheaf.Microlocal

noncomputable section

namespace ComplementaryLemmas

variable {X Y : TopCat.{u}}

/-- The sections over an open set, as a functor. -/
def sectionsOver (k : Type u) [Field k] (U : Opens X) :
    X.Sheaf (ModuleCat.{u} k) ⥤ ModuleCat.{u} k :=
  TopCat.Sheaf.forget (ModuleCat.{u} k) X ⋙ (evaluation _ _).obj (op U)

variable {k : Type u} [Field k]

instance (U : Opens X) : (sectionsOver k U).Additive := ⟨rfl⟩

instance (U : Opens X) : PreservesFiniteLimits (sectionsOver k U) :=
  inferInstanceAs (PreservesFiniteLimits (sheafToPresheaf (Opens.grothendieckTopology X)
    (ModuleCat.{u} k) ⋙ (evaluation _ _).obj (op U)))

/-- The germs at a point with a least neighbourhood are the sections over it. -/
theorem isIso_germ {x : X} {U : Opens X} (hx : x ∈ U) (h : ∀ V : Opens X, x ∈ V → U ≤ V)
    (F : X.Sheaf (ModuleCat.{u} k)) : IsIso (F.presheaf.germ U x hx) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨fun s t hst ↦ ?_, fun a ↦ ?_⟩
  · obtain ⟨W, hW, i, i', e⟩ := F.presheaf.germ_eq x hx hx s t hst
    obtain rfl := le_antisymm i.le (h W hW)
    simpa [Subsingleton.elim i (𝟙 _), Subsingleton.elim i' (𝟙 _)] using e
  · obtain ⟨V, hV, s, hs⟩ := F.presheaf.exists_germ_eq a
    refine ⟨F.presheaf.map (homOfLE (h V hV)).op s, ?_⟩
    rw [← hs]
    exact F.presheaf.germ_res_apply (homOfLE (h V hV)) x hx s

/-- The stalk at a point with a least neighbourhood is the functor of sections over it. -/
def sectionsIsoStalk {x : X} {U : Opens X} (hx : x ∈ U) (h : ∀ V : Opens X, x ∈ V → U ≤ V) :
    sectionsOver k U ≅ moduleStalk k x :=
  NatIso.ofComponents (fun F ↦ @asIso _ _ _ _ (F.presheaf.germ U x hx) (isIso_germ hx h F))
    fun f ↦ (TopCat.Presheaf.stalkFunctor_map_germ U x hx f.hom).symm

/-- The stalk of a direct image at a point with a least neighbourhood consists of the sections over
the preimage of this neighbourhood. -/
def pushforwardIsoSections (f : X ⟶ Y) {y : Y} {V : Opens Y} (hy : y ∈ V)
    (h : ∀ W : Opens Y, y ∈ W → V ≤ W) :
    pushforward (ModuleCat.{u} k) f ⋙ moduleStalk k y ≅ sectionsOver k ((Opens.map f).obj V) :=
  Functor.isoWhiskerLeft (pushforward (ModuleCat.{u} k) f) (sectionsIsoStalk hy h).symm

/-- Two sections agreeing on the intersection glue. -/
theorem exists_resSection_eq (F : X.Sheaf (ModuleCat.{u} k)) {V W : Opens X}
    (x : F.obj.obj (op V)) (y : F.obj.obj (op W))
    (h : F.resSection (inf_le_left : V ⊓ W ≤ V) x = F.resSection inf_le_right y) :
    ∃ s : F.obj.obj (op (V ⊔ W)),
      F.resSection le_sup_left s = x ∧ F.resSection le_sup_right s = y := by
  let t : ∀ b : Bool, F.obj.obj (op (if b then V else W))
    | true => x
    | false => y
  obtain ⟨s, hs, -⟩ := F.existsUnique_gluing' (fun b : Bool ↦ if b then V else W) (V ⊔ W)
    (fun b ↦ homOfLE (by cases b; exacts [le_sup_right, le_sup_left]))
    (sup_le (le_iSup_of_le true le_rfl) (le_iSup_of_le false le_rfl)) t (by
      rintro (_ | _) (_ | _)
      · rfl
      · have := congrArg (F.resSection (inf_comm W V).le) h.symm
        rwa [resSection_resSection, resSection_resSection] at this
      · exact h
      · rfl)
  exact ⟨s, hs true, hs false⟩

/-- If the first cohomology over `V ∪ W` vanishes, then every section over `V ∩ W` is a difference
of sections over `V` and over `W`. -/
theorem exists_resSection_sub_eq {F : X.Sheaf (ModuleCat.{u} k)} (I : InjectiveResolution F)
    {V W : Opens X} (h : ((I.cocomplex.sc' 0 1 2).map (sectionsOver k (V ⊔ W))).Exact)
    (σ : F.obj.obj (op (V ⊓ W))) :
    ∃ x y, F.resSection (inf_le_left : V ⊓ W ≤ V) x - F.resSection inf_le_right y = σ := by
  let i : F ⟶ I.cocomplex.X 0 := I.ι.f 0
  let d : I.cocomplex.X 0 ⟶ I.cocomplex.X 1 := I.cocomplex.d 0 1
  let d' : I.cocomplex.X 1 ⟶ I.cocomplex.X 2 := I.cocomplex.d 1 2
  have hid (U : Opens X) (s : F.obj.obj (op U)) : d.hom.app (op U) (i.hom.app (op U) s) = 0 := by
    change (i ≫ d).hom.app (op U) s = 0
    rw [show i ≫ d = 0 from I.ι_f_zero_comp_complex_d]
    rfl
  have hdd (U : Opens X) (s : (I.cocomplex.X 0).obj.obj (op U)) :
      d'.hom.app (op U) (d.hom.app (op U) s) = 0 := by
    change (d ≫ d').hom.app (op U) s = 0
    rw [show d ≫ d' = 0 from I.cocomplex.d_comp_d 0 1 2]
    rfl
  have h0 (U : Opens X) := ((Functor.preservesFiniteLimits_tfae (sectionsOver k U)).out 3 1 rfl
    rfl).1 inferInstance (ShortComplex.mk i d I.ι_f_zero_comp_complex_d)
      ⟨ShortComplex.exact_of_f_is_kernel _ I.isLimitKernelFork,
        inferInstanceAs (Mono (I.ι.f 0))⟩
  have hker (U : Opens X) (e : (I.cocomplex.X 0).obj.obj (op U)) (he : d.hom.app (op U) e = 0) :
      ∃ x : F.obj.obj (op U), i.hom.app (op U) x = e :=
    (ShortComplex.moduleCat_exact_iff _).1 (h0 U).1 e he
  have hinj (U : Opens X) : Function.Injective (i.hom.app (op U)) :=
    (ModuleCat.mono_iff_injective _).1 (h0 U).2
  obtain ⟨τ, hτ⟩ := resSection_surjective_of_injective (I.cocomplex.X 0)
    (inf_le_left : V ⊓ W ≤ V) (i.hom.app _ σ)
  obtain ⟨ω, hω, hω'⟩ := exists_resSection_eq (I.cocomplex.X 1) (d.hom.app (op V) τ)
    (0 : (I.cocomplex.X 1).obj.obj (op W)) (by rw [← app_resSection, hτ, hid, map_zero])
  have hd'ω : d'.hom.app (op (V ⊔ W)) ω = 0 := by
    refine (I.cocomplex.X 2).eq_of_locally_eq₂ (homOfLE le_sup_left) (homOfLE le_sup_right) le_rfl
      _ _ ?_ ?_
    · refine (app_resSection d' le_sup_left ω).symm.trans ?_
      rw [hω, hdd, map_zero]
    · refine (app_resSection d' le_sup_right ω).symm.trans ?_
      rw [hω', map_zero, map_zero]
  obtain ⟨η, hη⟩ : ∃ η : (I.cocomplex.X 0).obj.obj (op (V ⊔ W)), d.hom.app _ η = ω :=
    (ShortComplex.moduleCat_exact_iff _).1 h ω hd'ω
  obtain ⟨x, hx⟩ := hker V (τ - (I.cocomplex.X 0).resSection le_sup_left η) (by
    rw [map_sub, app_resSection, hη, hω, sub_self])
  obtain ⟨y, hy⟩ := hker W (- (I.cocomplex.X 0).resSection le_sup_right η) (by
    rw [map_neg, app_resSection, hη, hω', neg_zero])
  refine ⟨x, y, hinj _ ?_⟩
  rw [map_sub, app_resSection, app_resSection, hx, hy, map_sub, map_neg, resSection_resSection,
    resSection_resSection, hτ, sub_neg_eq_add, sub_add_cancel]

end ComplementaryLemmas
