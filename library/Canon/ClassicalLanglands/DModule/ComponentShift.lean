import Canon.ClassicalLanglands.DModule.Dimension
import Canon.Lemmas.ClassicalLanglands.DifferentialOperators.SmoothCoordinates
import Canon.Lemmas.ClassicalLanglands.LocalFrame.CoordinateCount
import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenExtension
import Canon.Lemmas.ClassicalLanglands.SheafOfModules.GrothendieckAbelian
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Shifting a complex of sheaves componentwise

For pairwise disjoint opens covering a space, almost all empty, a complex of sheaves of modules is
the finite sum of its extensions from these opens. Shifting the summand of each open by its own
integer gives the shift of the complex componentwise, such as the shift by the dimension of a
smooth scheme. On a compact space almost all opens of such a cover are empty.

## Main definitions

* `ClassicalLanglands.componentShift`: the componentwise shift on derived categories.
-/

noncomputable section

universe w u

open CategoryTheory Limits TopologicalSpace Opposite

namespace ClassicalLanglands

variable {T : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology T) RingCat.{u})

section Clopen

variable {W : Opens T}

/-- A sheaf of modules on a space agrees on two sections if they agree on an open and its closed
complement. -/
lemma sheafOfModules_ext_clopen (hW : IsClosed (W : Set T)) (M : SheafOfModules.{u} R)
    {V : Opens T} {a b : M.val.obj (op V)}
    (h₁ : resHom M (inf_le_right : W ⊓ V ≤ V) a = resHom M (inf_le_right : W ⊓ V ≤ V) b)
    (h₂ : resHom M (inf_le_right : (⟨(W : Set T)ᶜ, hW.isOpen_compl⟩ : Opens T) ⊓ V ≤ V) a =
      resHom M (inf_le_right : (⟨(W : Set T)ᶜ, hW.isOpen_compl⟩ : Opens T) ⊓ V ≤ V) b) :
    a = b := by
  refine TopCat.Sheaf.eq_of_locally_eq' (⟨M.val.presheaf, M.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat T)
    (fun c : ULift.{u} Bool => bif c.down then W ⊓ V
      else (⟨(W : Set T)ᶜ, hW.isOpen_compl⟩ : Opens T) ⊓ V) V
    (fun c => homOfLE (by cases c.down <;> exact inf_le_right)) (fun x hx => ?_) a b ?_
  · by_cases hxW : x ∈ W
    · exact Opens.mem_iSup.2 ⟨⟨true⟩, hxW, hx⟩
    · exact Opens.mem_iSup.2 ⟨⟨false⟩, hxW, hx⟩
  · rintro ⟨_ | _⟩
    · exact h₂
    · exact h₁

lemma exists_extendByZero (hW : IsClosed (W : Set T)) (M : SheafOfModules.{u} R) (V : Opens T)
    (s : M.val.obj (op (W ⊓ V))) :
    ∃! a : M.val.obj (op V), resHom M (inf_le_right : W ⊓ V ≤ V) a = s ∧
      resHom M (inf_le_right : (⟨(W : Set T)ᶜ, hW.isOpen_compl⟩ : Opens T) ⊓ V ≤ V) a = 0 := by
  let W' : Opens T := ⟨(W : Set T)ᶜ, hW.isOpen_compl⟩
  let U : ULift.{u} Bool → Opens T := fun c => bif c.down then W ⊓ V else W' ⊓ V
  let sf : ∀ c, M.val.obj (op (U c)) := fun c => match c with
    | ⟨true⟩ => s
    | ⟨false⟩ => 0
  have hempty : ∀ (S : Opens T), S ≤ W → S ≤ W' → ∀ a b : M.val.obj (op S), a = b :=
    fun S h h' a b => TopCat.Sheaf.eq_of_locally_eq'
      (⟨M.val.presheaf, M.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat T)
      (fun e : PEmpty.{u + 1} => e.elim) S (fun e => e.elim)
      (fun x hx => (h' hx (h hx)).elim) a b fun e => e.elim
  obtain ⟨a, ha, huniq⟩ := TopCat.Sheaf.existsUnique_gluing'
    (⟨M.val.presheaf, M.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat T) U V
    (fun c => homOfLE (by rcases c with ⟨_ | _⟩ <;> exact inf_le_right)) (fun x hx => by
      by_cases hxW : x ∈ W
      · exact Opens.mem_iSup.2 ⟨⟨true⟩, hxW, hx⟩
      · exact Opens.mem_iSup.2 ⟨⟨false⟩, hxW, hx⟩) sf (by
      rintro ⟨_ | _⟩ ⟨_ | _⟩
      · rfl
      · exact hempty _ (inf_le_right.trans inf_le_left) (inf_le_left.trans inf_le_left) _ _
      · exact hempty _ (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left) _ _
      · rfl)
  refine ⟨a, ⟨ha ⟨true⟩, ha ⟨false⟩⟩, fun b hb => huniq b ?_⟩
  rintro ⟨_ | _⟩
  · exact hb.2
  · exact hb.1

/-- The section over `V` which is a given one on `W` and zero outside. -/
def extendByZeroApp (hW : IsClosed (W : Set T)) (M : SheafOfModules.{u} R) (V : Opens T) :
    M.val.obj (op (W ⊓ V)) →+ M.val.obj (op V) :=
  AddMonoidHom.mk' (fun s => (exists_extendByZero R hW M V s).choose) fun s t => by
    obtain ⟨hs, hs'⟩ := (exists_extendByZero R hW M V s).choose_spec.1
    obtain ⟨ht, ht'⟩ := (exists_extendByZero R hW M V t).choose_spec.1
    exact ((exists_extendByZero R hW M V (s + t)).choose_spec.2 _
      ⟨by rw [map_add, hs, ht], by rw [map_add, hs', ht', add_zero]⟩).symm

lemma res_extendByZeroApp (hW : IsClosed (W : Set T)) (M : SheafOfModules.{u} R) (V : Opens T)
    (s : M.val.obj (op (W ⊓ V))) :
    resHom M (inf_le_right : W ⊓ V ≤ V) (extendByZeroApp R hW M V s) = s :=
  (exists_extendByZero R hW M V s).choose_spec.1.1

lemma res_compl_extendByZeroApp (hW : IsClosed (W : Set T)) (M : SheafOfModules.{u} R)
    (V : Opens T) (s : M.val.obj (op (W ⊓ V))) :
    resHom M (inf_le_right : (⟨(W : Set T)ᶜ, hW.isOpen_compl⟩ : Opens T) ⊓ V ≤ V)
      (extendByZeroApp R hW M V s) = 0 :=
  (exists_extendByZero R hW M V s).choose_spec.1.2

/-- For a clopen `W`, a module is a direct summand of itself through its extension from `W`. -/
def extendFromClopenSection (hW : IsClosed (W : Set T)) (M : SheafOfModules.{u} R) :
    (extendFromOpen W R).obj M ⟶ M :=
  homOfApp (M := (extendFromOpen W R).obj M) (N := M)
    (fun V => extendByZeroApp R hW M V)
    (fun {V V'} h (s : M.val.obj (op (W ⊓ V))) => by
      change extendByZeroApp R hW M V' (resHom M (inf_le_inf_left W h) s) =
        resHom M h (extendByZeroApp R hW M V s)
      refine sheafOfModules_ext_clopen R hW M ?_ ?_
      · rw [res_extendByZeroApp, resHom_resHom, ← resHom_resHom M (inf_le_inf_left W h) inf_le_right,
          res_extendByZeroApp]
      · rw [res_compl_extendByZeroApp, resHom_resHom,
          ← resHom_resHom M (inf_le_inf_left _ h) inf_le_right, res_compl_extendByZeroApp, map_zero])
    fun V r (s : M.val.obj (op (W ⊓ V))) => by
      change extendByZeroApp R hW M V
          (R.obj.map (homOfLE (inf_le_right : W ⊓ V ≤ V)).op r • s) =
        r • extendByZeroApp R hW M V s
      refine sheafOfModules_ext_clopen R hW M ?_ ?_
      · rw [res_extendByZeroApp, resHom_smul, res_extendByZeroApp]
      · rw [res_compl_extendByZeroApp, resHom_smul, res_compl_extendByZeroApp, smul_zero]

lemma extendFromClopenSection_unit (hW : IsClosed (W : Set T)) (M : SheafOfModules.{u} R) :
    extendFromClopenSection R hW M ≫ (extendFromOpenUnit W R).app M = 𝟙 _ :=
  SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun V => ModuleCat.hom_ext <|
    LinearMap.ext fun (s : M.val.obj (op (W ⊓ V.unop))) => res_extendByZeroApp R hW M V.unop s

lemma extendFromClopenSection_naturality (hW : IsClosed (W : Set T))
    {M N : SheafOfModules.{u} R} (φ : M ⟶ N) :
    (extendFromOpen W R).map φ ≫ extendFromClopenSection R hW N =
      extendFromClopenSection R hW M ≫ φ :=
  SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun V => ModuleCat.hom_ext <|
    LinearMap.ext fun (s : M.val.obj (op (W ⊓ V.unop))) => by
      have nat : ∀ {V' : Opens T} (h : V' ≤ V.unop) (a : M.val.obj V),
          resHom N h (φ.val.app V a) = φ.val.app (op V') (resHom M h a) :=
        fun h a => (PresheafOfModules.naturality_apply φ.val (homOfLE h).op a).symm
      change extendByZeroApp R hW N V.unop (φ.val.app (op (W ⊓ V.unop)) s) =
        φ.val.app V (extendByZeroApp R hW M V.unop s)
      refine sheafOfModules_ext_clopen R hW N (V := V.unop) ?_ ?_
      · refine (res_extendByZeroApp R hW N V.unop _).trans ?_
        exact ((congrArg (φ.val.app _) (res_extendByZeroApp R hW M V.unop s)).symm.trans
          (nat _ _).symm)
      · refine (res_compl_extendByZeroApp R hW N V.unop _).trans ?_
        exact ((map_zero (φ.val.app (op _)).hom).symm.trans
          ((congrArg (φ.val.app _) (res_compl_extendByZeroApp R hW M V.unop s)).symm.trans
            (nat _ _).symm))

/-- Extension from a clopen is exact: it is a direct summand of the identity. -/
lemma preservesHomology_extendFromOpen (hW : IsClosed (W : Set T)) :
    (extendFromOpen W R).PreservesHomology := by
  let F := extendFromOpen W R
  let η := extendFromOpenUnit W R
  have hσ : ∀ M, extendFromClopenSection R hW M ≫ η.app M = 𝟙 _ :=
    extendFromClopenSection_unit R hW
  refine F.preservesHomology_of_map_exact fun S hS => ?_
  rw [ShortComplex.exact_iff_exact_up_to_refinements]
  intro A x hx
  obtain ⟨A', π, hπ, y, hy⟩ := hS.exact_up_to_refinements (x ≫ extendFromClopenSection R hW S.X₂)
    (by
      refine (Category.assoc _ _ _).trans ((congrArg (x ≫ ·)
        (extendFromClopenSection_naturality R hW S.g).symm).trans ?_)
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hx).trans zero_comp))
  refine ⟨A', π, hπ, y ≫ η.app S.X₁, ?_⟩
  refine Eq.trans ?_ (Category.assoc y (η.app S.X₁) (S.map F).f).symm
  refine Eq.trans ?_ (congrArg (y ≫ ·) (η.naturality S.f))
  refine ((congrArg (π ≫ x ≫ ·) (hσ S.X₂)).trans (congrArg (π ≫ ·) (Category.comp_id x))).symm.trans ?_
  refine Eq.trans ?_ (Category.assoc y S.f (η.app S.X₂))
  exact ((congrArg (π ≫ ·) (Category.assoc _ _ _).symm).trans
    (Category.assoc _ _ _).symm).trans (congrArg (· ≫ η.app S.X₂) hy)

end Clopen

section Family

variable {ι : Type*} {W : ι → Opens T}

lemma isClosed_of_cover (hdisj : Pairwise fun i j => W i ⊓ W j = ⊥) (hcov : ⨆ i, W i = ⊤)
    (i : ι) : IsClosed (W i : Set T) := by
  refine ⟨isOpen_iff_forall_mem_open.2 fun x hx => ?_⟩
  obtain ⟨j, hj⟩ := Opens.mem_iSup.1 (hcov.ge (trivial : x ∈ (⊤ : Opens T)))
  refine ⟨W j, fun y hyj hyi => ?_, (W j).isOpen, hj⟩
  have hne : j ≠ i := fun e => hx (e ▸ hj)
  exact (hdisj hne).le (show y ∈ W j ⊓ W i from ⟨hyj, hyi⟩)

/-- The indices of the non-empty members of a cover of the space by pairwise disjoint opens. A
family of opens that is no such cover has none. -/
def CoverIndex (W : ι → Opens T) : Type _ :=
  {i // W i ≠ ⊥ ∧ (Pairwise fun i j => W i ⊓ W j = ⊥) ∧ ⨆ i, W i = ⊤}

instance [Finite ι] : Finite (CoverIndex W) :=
  inferInstanceAs (Finite {_i // _})

/-- Only finitely many members of a disjoint open cover of a compact space are non-empty. -/
instance finite_coverIndex [CompactSpace T] : Finite (CoverIndex W) := by
  obtain ⟨t, ht⟩ : ∃ t : Finset ι, (⨆ i, W i = ⊤) → Set.univ ⊆ ⋃ i ∈ t, (W i : Set T) := by
    by_cases hcov : ⨆ i, W i = ⊤
    · obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun i => (W i : Set T))
        (fun i => (W i).isOpen) fun x _ => Set.mem_iUnion.2
          (Opens.mem_iSup.1 (hcov.ge (trivial : x ∈ (⊤ : Opens T))))
      exact ⟨t, fun _ => ht⟩
    · exact ⟨∅, fun h => (hcov h).elim⟩
  refine Set.Finite.to_subtype ((t.finite_toSet).subset fun i ⟨hi, hdisj, hcov⟩ => ?_)
  obtain ⟨x, hxi⟩ := Set.nonempty_iff_ne_empty.2 fun h => hi (Opens.ext h)
  obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.1 (ht hcov (Set.mem_univ x))
  by_contra hit
  exact (hdisj (fun e : i = j => hit (e ▸ hj))).le (show x ∈ W i ⊓ W j from ⟨hxi, hxj⟩)

lemma finite_nonempty_of_cover [Finite (CoverIndex W)]
    (hdisj : Pairwise fun i j => W i ⊓ W j = ⊥) (hcov : ⨆ i, W i = ⊤) : Finite {i // W i ≠ ⊥} :=
  Finite.of_injective (β := CoverIndex W) (fun i => ⟨i.1, i.2, hdisj, hcov⟩) fun _ _ h =>
    Subtype.ext (congrArg (fun i : CoverIndex W => i.1) h)

variable [HasDerivedCategory.{w} (SheafOfModules.{u} R)]

/-- The part on a clopen of a complex of sheaves of modules, shifted. -/
def shiftedPart {V : Opens T} (hV : IsClosed (V : Set T)) (n : ℤ) :
    DerivedCategory (SheafOfModules.{u} R) ⥤ DerivedCategory (SheafOfModules.{u} R) :=
  haveI := preservesHomology_extendFromOpen R hV
  haveI : PreservesFiniteLimits (extendFromOpen V R) :=
    (extendFromOpen V R).preservesFiniteLimits_of_preservesHomology
  haveI : PreservesFiniteColimits (extendFromOpen V R) :=
    (extendFromOpen V R).preservesFiniteColimits_of_preservesHomology
  (extendFromOpen V R).mapDerivedCategory ⋙ shiftFunctor _ n

/-- The shift of a complex of sheaves componentwise: for pairwise disjoint opens `W i` covering the
space, finitely many of them non-empty, the sum of the parts of the complex on the `W i`, the one
on `W i` shifted by `d i`. On a compact space only finitely many members of such a cover are
non-empty.
See more: standard textbooks
Convention: the sum is over the finitely many non-empty `W i`. -/
def componentShift [Finite (CoverIndex W)] (hdisj : Pairwise fun i j => W i ⊓ W j = ⊥)
    (hcov : ⨆ i, W i = ⊤) (d : ι → ℤ) :
    DerivedCategory (SheafOfModules.{u} R) ⥤ DerivedCategory (SheafOfModules.{u} R) :=
  haveI := finite_nonempty_of_cover hdisj hcov
  { obj := fun M => ⨁ fun i : {i // W i ≠ ⊥} =>
      (shiftedPart R (isClosed_of_cover hdisj hcov i.1) (d i.1)).obj M
    map := fun φ => biproduct.map fun i : {i // W i ≠ ⊥} =>
      (shiftedPart R (isClosed_of_cover hdisj hcov i.1) (d i.1)).map φ
    map_id := fun M => by
      refine biproduct.hom_ext _ _ fun i => ?_
      simp
    map_comp := fun φ ψ => by
      refine biproduct.hom_ext _ _ fun i => ?_
      simp }

end Family

section Scheme

open AlgebraicGeometry DerivedGeometry

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]

omit [Smooth X.hom] in
/-- The parts of different dimensions are disjoint. -/
lemma pairwise_disjoint_dimensionLocus :
    Pairwise fun n m => dimensionLocus X n ⊓ dimensionLocus X m = ⊥ := fun n m h => by
  refine eq_bot_iff.2 fun x ⟨hn, hm⟩ => ?_
  obtain ⟨V, hV, hxV, hVn⟩ := exists_standardSmooth_of_mem_dimensionLocus hn
  exact absurd (eq_of_mem_dimensionLocus hV hVn hxV hm).symm h

/-- A smooth scheme is covered by its parts. -/
lemma iSup_dimensionLocus : ⨆ n, dimensionLocus X n = ⊤ :=
  eq_top_iff.2 fun x _ => by
    obtain ⟨n, V, hV, hx, h⟩ := exists_standardSmooth_nhd (X := X) x
    exact Opens.mem_iSup.2 ⟨n, le_dimensionLocus hV h hx⟩

omit [Smooth X.hom] in
/-- A quasi-compact scheme over a field is compact. -/
lemma compactSpace_of_quasiCompact [QuasiCompact X.hom] : CompactSpace X.left :=
  QuasiCompact.compactSpace_of_compactSpace X.hom

end Scheme

end ClassicalLanglands
