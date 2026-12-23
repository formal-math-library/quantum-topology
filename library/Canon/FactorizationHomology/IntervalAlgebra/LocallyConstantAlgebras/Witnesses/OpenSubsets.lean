/-
Factorization algebras on an interval and their values on disks.
-/
import Canon.FactorizationHomology.LocallyConstant
import Canon.Lemmas.FactorizationHomology.AssocRL.ComponentValues
import Canon.Lemmas.InfinityCat.SymmetricMonoidalCoCartesianCriterion
import Canon.Lemmas.Topology.LineOrCircle

/-!
# Factorization algebras on an interval and their values on disks

A factorization algebra on an interval has a value on every open subset, so on every disk of the
interval.  It takes the disjoint union of disks to the tensor product.  If it inverts the inclusions
among intervals of the same kind, then it inverts the isotopy equivalences of disks.

## Main definitions and results

* `ComparisonTheorems.IntervalAlgebra.OpenSubsets.opens`: disks as open subsets.
* `ComparisonTheorems.IntervalAlgebra.OpenSubsets.isSymMonFunctor_opens`
* `ComparisonTheorems.IntervalAlgebra.OpenSubsets.isSymMonFunctor_line`: the case of the line.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Set
open TopologicalSpace InfinityCat FactorizationHomology FactorizationHomology.IntervalOp

noncomputable section

namespace ComparisonTheorems.IntervalAlgebra.OpenSubsets

section Families

variable {X : Type u} [TopologicalSpace X] {U V W : OpenFam X}

/-- A morphism that keeps some members of a family and forgets the others is inert. -/
theorem isInertEdgeOver_of_keeps (f : U ⟶ V)
    (hf : ∀ j, ∃ i, (∀ i', f.1 i' = some j ↔ i' = i) ∧ V.mem j = U.mem i) :
    IsInertEdgeOver (OpenFam.proj X) (ComposableArrows.mk₁ f) := by
  choose i hi hm using hf
  refine ⟨fun j => ⟨i j, (hi j _).2 rfl, fun i' => (hi j i').1⟩,
    (isCoCartesianEdge_nerveMap_mk₁_iff (OpenFam.index X) f).2 fun Z g w hw => ?_⟩
  have hg j : g.1 (i j) = w j :=
    (congrFun hw (i j)).symm.trans (congrArg (Option.bind · w) ((hi j _).2 rfl))
  refine ⟨⟨w, fun j b hb => (hm j).trans_le (g.2.1 _ b ((hg j).trans hb)),
    fun j k b hj hk hne => ?_⟩, ⟨rfl, Subtype.ext hw⟩, fun h hh => Subtype.ext hh.1⟩
  rw [hm, hm]
  exact g.2.2 _ _ b ((hg j).trans hj) ((hg k).trans hk) fun h => hne (Option.some.inj
    (((hi j _).2 rfl).symm.trans ((congrArg f.1 h).trans ((hi k _).2 rfl))))

/-- The projection of a family to one of its members. -/
def toMember (V : OpenFam X) (b : Fin V.card) : V ⟶ OpenFam.single.obj (V.mem b) :=
  ⟨FinPtd.rho.{0} V.card b, fun _ _ ha => (congrArg V.mem
      (Option.ite_none_right_eq_some.1 ha).1).le, fun _ _ _ ha ha' hne =>
    absurd ((Option.ite_none_right_eq_some.1 ha).1.trans
      (Option.ite_none_right_eq_some.1 ha').1.symm) hne⟩

/-- The projection to a member is inert. -/
theorem isInertEdgeOver_toMember (V : OpenFam X) (b : Fin V.card) :
    IsInertEdgeOver (OpenFam.proj X) (ComposableArrows.mk₁ (toMember V b)) :=
  isInertEdgeOver_of_keeps _ fun j => ⟨b, fun a => by
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) j 0
    exact Option.ite_none_right_eq_some.trans (and_iff_left rfl), rfl⟩

variable {C : SymmetricMonoidalInfinityCategory.{u}} {A : nerve (OpenFam X) ⟶ C.total}

/-- The composite of two morphisms that go to coCartesian edges. -/
theorem isCoCartesianEdge_comp {f : U ⟶ V} {g : V ⟶ W}
    (hf : IsCoCartesianEdge C.proj ((nerve.edgeMk f).map A).edge)
    (hg : IsCoCartesianEdge C.proj ((nerve.edgeMk g).map A).edge) :
    IsCoCartesianEdge C.proj ((nerve.edgeMk (f ≫ g)).map A).edge := by
  have hin : InnerFibration C.proj := C.isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  obtain ⟨t⟩ := (nerve.nonempty_compStruct_iff f g (f ≫ g)).2 rfl
  have t := t.map A
  exact t.d₁ ▸ IsCoCartesianEdge.long_of_triangle hin t.simplex (t.d₂.symm ▸ hf) (t.d₀.symm ▸ hg)

/-- **A factorization algebra sends a morphism of families to a coCartesian edge** if it does so
with the inclusion, in every member of the target, of the union of the members sent to it. -/
theorem isCoCartesianEdge_map (hA : IsFactorizationAlgebra C A) (f : U ⟶ V)
    (hf : ∀ (b) (O : Opens X) (hO : O ≤ V.mem b), O = ⨆ (a) (_ : f.1 a = some b), U.mem a →
      IsCoCartesianEdge C.proj ((nerve.edgeMk (OpenFam.single.map (homOfLE hO))).map A).edge) :
    IsCoCartesianEdge C.proj ((nerve.edgeMk f).map A).edge := by
  have hq {U V : OpenFam X} (f : U ⟶ V) : C.proj.app _ ((nerve.edgeMk f).map A).edge =
      (nerve.edgeMk ((OpenFam.index X).map f)).edge :=
    (congrArg (fun φ : nerve (OpenFam X) ⟶ NFin.{u} => φ.app (op ⦋1⦌) (ComposableArrows.mk₁ f :))
      hA.1.1).trans (ComposableArrows.ext₁ rfl rfl
        ((Category.id_comp _).trans (Category.comp_id _)).symm)
  refine C.isSymmetricMonoidal.isCoCartesianEdge_of_rho _ (n := V.card) ?_ fun b =>
    ⟨_, (nerve.edgeMk (toMember V b)).map A, _, (hA.1.2 _ (isInertEdgeOver_toMember V b)).2, hq _,
      ((nerve.nonempty_compStruct_iff f _ (f ≫ _)).2 rfl).map fun t => t.map A, ?_⟩
  · exact (congrArg (fun φ : nerve (OpenFam X) ⟶ NFin.{u} => φ.app (op ⦋0⦌) (nerveEquiv.symm V :))
      hA.1.1).trans (ComposableArrows.ext₀ rfl)
  · let S := {a // f.1 a = some b}
    let e : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
    let F : OpenFam X := ⟨Fintype.card S, fun i => U.mem (e.symm i)⟩
    let α (a : Fin U.card) : Option (Fin F.card) :=
      if h : f.1 a = some b then some (e ⟨a, h⟩) else none
    have hα (a i) : α a = some i ↔ a = e.symm i := by
      refine ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨h, h'⟩ := Option.dite_none_right_eq_some.1 h
        rw [← Option.some.inj h', e.symm_apply_apply]
      · subst h
        exact (dif_pos (e.symm i).2).trans (congrArg some (e.apply_symm_apply i))
    let r : U ⟶ F := ⟨α, fun a i h => (congrArg U.mem ((hα a i).1 h)).le, fun a a' i h h' hne =>
      absurd (((hα a i).1 h).trans ((hα a' i).1 h').symm) hne⟩
    have hF : Pairwise fun i j => Disjoint (F.mem i : Set X) (F.mem j) := fun i j hne =>
      f.2.2 _ _ b (e.symm i).2 (e.symm j).2 fun h => hne (e.symm.injective (Subtype.ext h))
    have hO : ⨆ i, F.mem i = ⨆ (a) (_ : f.1 a = some b), U.mem a :=
      (e.symm.iSup_comp (g := fun a : S => U.mem a)).trans iSup_subtype
    have hle : ⨆ i, F.mem i ≤ V.mem b := iSup_le fun i => f.2.1 _ b (e.symm i).2
    have h : f ≫ toMember V b = r ≫ F.toUnion hF ≫ OpenFam.single.map (homOfLE hle) := by
      refine Subtype.ext (funext fun a => ?_)
      change (f.1 a).bind (FinPtd.rho.{0} V.card b) = (α a).bind fun _ => some (0 : Fin 1)
      by_cases ha : f.1 a = some b
      · rw [ha, show α a = _ from dif_pos ha]
        exact if_pos rfl
      · rw [show α a = _ from dif_neg ha]
        cases hj : f.1 a with
        | none => rfl
        | some j => exact if_neg fun h : j = b => ha (h ▸ hj)
    rw [h]
    exact isCoCartesianEdge_comp
      (hA.1.2 _ (isInertEdgeOver_of_keeps r fun i => ⟨_, (hα · i), rfl⟩)).2
      (isCoCartesianEdge_comp (hA.2.1 F hF) (hf b _ hle hO))

end Families

/-! ### Disks of an interval -/

section Disks

variable {X : Type (u + 1)} [TopologicalSpace X] {J : Set ℝ} (p : X ≃ₜ J)

/-- A disk of `J` as an open subset of a space homeomorphic to `J`. -/
def toOpen {U : Set ℝ} (hU : IsDiscLike J U) : Opens X :=
  ⟨{x | (p x : ℝ) ∈ U}, by
    obtain ⟨O, hO, rfl⟩ := hU.exists_isOpen
    rw [show {x | (p x : ℝ) ∈ O ∩ J} = (fun x => (p x : ℝ)) ⁻¹' O from
      ext fun x => and_iff_left (p x).2]
    exact hO.preimage (continuous_subtype_val.comp p.continuous)⟩

/-- Families of disks of `J` as families of open subsets. -/
def toOpens : Fam.{u} J ⥤ OpenFam X where
  obj F := ⟨F.card, fun i => toOpen p (F.down.2 i).2⟩
  map f := ⟨f.down.1, fun i j h _ hx => f.down.2.2 i j h hx, fun i i' j h h' hne =>
    disjoint_left.2 fun _ hx hx' => disjoint_left.1 (f.down.2.1 i i' j h h' hne) hx hx'⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The disks of `J` as open subsets. -/
def opens : (IntervalOp.{u} J).1 ⟶ nerve (OpenFam X) where
  app _ := ↾fun F => ((toOpens p).mapComposableArrows _).obj F

variable {C : SymmetricMonoidalInfinityCategory.{u + 1}} {A : nerve (OpenFam X) ⟶ C.total}

/-- The edge of a morphism of families of disks. -/
theorem opens_mk₁ {F G : Fam.{u} J} (f : F ⟶ G) :
    (opens p ≫ A).app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
      ((nerve.edgeMk ((toOpens p).map f)).map A).edge :=
  congrArg (A.app _)
    (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- **A factorization algebra is a locally constant algebra on the disks of `J`** if it inverts the
inclusions among the intervals of `J` of the same kind. -/
theorem isSymMonFunctor_opens (hA : IsFactorizationAlgebra C A)
    (h : ∀ {I I' : Set ℝ} (hI : IsBasic J I) (hI' : IsBasic J I')
      (hle : toOpen p hI.isDiscLike ≤ toOpen p hI'.isDiscLike),
      IntervalFam.colour J I = IntervalFam.colour J I' → InfinityCat.IsInvertibleEdge
        (Edge.mk' (A.app _ (ComposableArrows.mk₁ (OpenFam.single.map (homOfLE hle)))))) :
    IsSymMonFunctor (IntervalOp J).2 C.proj (opens p ≫ A) ∧ IsLocallyConstant J (opens p ≫ A) := by
  have hC := C.isSymmetricMonoidal.isCoCartesianFibration
  have hin := hC.1
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory C.total := quasicategory_of_innerFibration C.proj
  have hF : SendsInert C.proj (IntervalFam.discs J ≫ opens p ≫ A) := fun {F G} f hf => by
    refine (congrArg (fun e => IsCoCartesianEdge C.proj ((opens p ≫ A).app _ e))
      (discs_mk₁ f)).mpr ((congrArg (IsCoCartesianEdge C.proj) (opens_mk₁ p _)).mpr
        (isCoCartesianEdge_map hA _ fun j O hO hOj => ?_))
    obtain ⟨i, hi, hi'⟩ := hf.1 j
    obtain rfl : O = toOpen p (F.down.2 i).2.isDiscLike := hOj.trans (le_antisymm
      (iSup₂_le fun i' h => (hi' i' h).symm ▸ le_rfl) (le_iSup₂_of_le i hi le_rfl))
    exact isCoCartesianEdge_of_isInvertibleEdge hin (Edge.mk' _) ((isInvertibleEdge_iff_edge _).1
      (h (F.down.2 i).2 (G.down.2 j).2 hO (hf.2 i j hi)))
  have hL (x : (IntervalOp.{u} J).1 _⦋0⦌) : IsCoCartesianEdge C.proj (SSet.yonedaEquiv
      (lift (SSet.const x) (𝟙 Δ[1]) ≫ nerveHomotopy (counit J) ≫ opens p ≫ A)) := by
    obtain ⟨F, rfl⟩ := nerveEquiv.symm.surjective x
    refine (congrArg (IsCoCartesianEdge C.proj) ((congrArg ((opens p ≫ A).app _)
      (component_nerveHomotopy (counit J) F)).trans (opens_mk₁ p _))).mpr
        (isCoCartesianEdge_map hA _ fun j O hO h => ?_)
    obtain rfl : O = toOpen p (F.down.2 j).2 := le_antisymm hO fun x hx => by
      obtain ⟨i, hi, hxi⟩ := (isDecomposition_ofComponents F).exists_mem j _ hx
      exact h ▸ Opens.mem_iSup.2 ⟨i, Opens.mem_iSup.2 ⟨hi, hxi⟩⟩
    exact isCoCartesianEdge_of_isInvertibleEdge hin _ ((isInvertibleEdge_iff_edge _).1
      ((isInvertibleEdge_edgeMk_of_isIso (𝟙 _)).map A))
  have h₀ : ι₀ ≫ nerveHomotopy (counit J) ≫ opens p ≫ A =
      componentsMap J ≫ IntervalFam.discs J ≫ opens p ≫ A :=
    (ι₀_nerveHomotopy_assoc (counit J) _).trans rfl
  have hq : (nerveHomotopy (counit J) ≫ opens p ≫ A) ≫ C.proj =
      nerveHomotopy (counit J) ≫ (IntervalOp J).2 :=
    congrArg (nerveHomotopy (counit J) ≫ opens p ≫ ·) hA.1.1
  rw [show opens p ≫ A = ι₁ ≫ nerveHomotopy (counit J) ≫ opens p ≫ A from
    ((ι₁_nerveHomotopy_assoc (counit J) _).trans (Category.id_comp _)).symm]
  exact ⟨isSymMonFunctor_end hC hF h₀ hq hL, isLocallyConstant_end hC hF h₀ hq hL⟩

/-- A disk of `J` is homeomorphic to the open subset that it gives. -/
def toOpenHomeomorph {U : Set ℝ} (hU : IsDiscLike J U) : toOpen p hU ≃ₜ U where
  toFun x := ⟨p x.1, x.2⟩
  invFun y := ⟨p.symm ⟨y, hU.subset y.2⟩, by
    change (p (p.symm _) : ℝ) ∈ U
    rw [p.apply_symm_apply]
    exact y.2⟩
  left_inv x := Subtype.ext (p.symm_apply_apply x.1)
  right_inv y := Subtype.ext (congrArg Subtype.val (p.apply_symm_apply ⟨y, hU.subset y.2⟩) :)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

end Disks

/-! ### The line -/

/-- The line as a set of real numbers. -/
def line : ULift.{u + 1} ℝ ≃ₜ (univ : Set ℝ) :=
  Homeomorph.ulift.trans (Homeomorph.Set.univ ℝ).symm

/-- **A locally constant factorization algebra on the line is a locally constant algebra on the
disks of the line.** -/
theorem isSymMonFunctor_line {C : SymmetricMonoidalInfinityCategory.{u + 1}}
    {A : nerve (OpenFam (ULift.{u + 1} ℝ)) ⟶ C.total}
    (hA : IsLocallyConstantFactorizationAlgebra 1 C A) :
    IsSymMonFunctor (IntervalOp univ).2 C.proj (opens line ≫ A) ∧
      IsLocallyConstant univ (opens line ≫ A) := by
  have he {I : Set ℝ} (hI : IsBasic univ I) :
      Nonempty (toOpen line.{u} hI.isDiscLike ≃ₜ (Fin 1 → ℝ)) := by
    obtain ⟨hne, hc, ho⟩ := isBasic_univ_iff.1 hI
    obtain ⟨e⟩ := OpenArc.nonempty_homeomorph_of_isOpen_isConnected ho ⟨hne, hc.isPreconnected⟩
    exact ⟨((toOpenHomeomorph line hI.isDiscLike).trans e).trans
      (Homeomorph.funUnique (Fin 1) ℝ).symm⟩
  exact isSymMonFunctor_opens line hA.1 fun hI hI' hle _ => hA.2 _ _ hle (he hI) (he hI')

end ComparisonTheorems.IntervalAlgebra.OpenSubsets
