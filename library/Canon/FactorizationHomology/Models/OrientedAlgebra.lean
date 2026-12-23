import Canon.FactorizationHomology.Models.OperadicTypes
import Canon.InfinityCat.Models.TypeProductsCoCartesian
import Canon.InfinityCat.Models.TypeProductsFree
import Canon.InfinityCat.Models.TypeProductsUnit
import Canon.AlgebraicTopology.FactorizationHomology.Basic.FramedEnAlgebra
import Canon.Lemmas.FactorizationHomology.OrientedUnion
import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.InfinityCat.LeftKanExtensionAlong
import Canon.Lemmas.InfinityCat.NerveConstCocone
import Canon.Lemmas.InfinityCat.OperadicNerveColimit
import Canon.Lemmas.InfinityCat.OperadicNerveFactor
import Canon.Lemmas.InfinityCat.OperadicNerveInvariant
import Canon.Lemmas.InfinityCat.OperadicNervePair
import Canon.Lemmas.InfinityCat.OperadicNerveSingle

/-!
# Framed `E_n`-algebras in truth values and in sets

* `OrientedMfld.isSymmetricMonoidal_mfldOp`, `OrientedMfld.isSymmetricMonoidal_discOp`: manifolds
  and discs, with disjoint union, are symmetric monoidal ∞-categories.
* `OrientedMfld.isFramedEnAlgebra_ofInvariant`: invariants as algebras in truth values.
* `OrientedMfld.isFramedEnAlgebra_ofMonoid`: a commutative monoid as an algebra in sets.
* `OrientedMfld.isFactorizationHomology_ofInvariant_iff`: factorization homology in truth values.
-/

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat Topology

noncomputable section

namespace OrientedMfld

variable {n : ℕ}

/-- The topological category of families of oriented manifolds. -/
abbrev MfldFam (n : ℕ) : Type 1 := OperadicNerve.Fam (points n) continuous_comp

theorem hinj : ∀ ⦃M N : OrientedMfld n⦄ (f : M ⟶ N), Function.Injective ((points n).map f) :=
  fun _ _ f => injective_points_map f

theorem exists_eq_mfldVertex (m : (underlying (mfldOp n).2 : SSet.{1}) _⦋0⦌) :
    ∃ M : OrientedMfld n, m = mfldVertex M := by
  obtain ⟨v, hv⟩ := m
  have h1 : (mfldOp n).2.app _ v = NFin.pt 1 := (vertex_mem_fibre_iff _ _ _).1 hv
  have h2 : v = OperadicNerve.vertex (OperadicNerve.family v) :=
    (OperadicNerve.vertex_family v).symm
  generalize OperadicNerve.family v = X at h2
  obtain ⟨k, Y⟩ := X
  have h3 : NFin.pt.{1} k = NFin.pt 1 :=
    (OperadicNerve.proj_app_vertex (⟨k, Y⟩ : MfldFam n)).symm.trans
      ((congrArg _ h2.symm).trans h1)
  obtain rfl : k = 1 := NFin.pt_injective h3
  refine ⟨Y 0, Subtype.ext (h2.trans ?_)⟩
  rw [show Y = fun _ => Y 0 from funext fun i => congrArg Y (Subsingleton.elim i 0)]
  rfl

/-- A family lies in the discs exactly when each of its members is a disjoint union of discs. -/
theorem vertex_mem_discOp_iff (X : MfldFam n) :
    (OperadicNerve.vertex X : (mfldOp n).1 _⦋0⦌) ∈ (discOp n).obj (op ⦋0⦌) ↔
      ∀ i, IsDiscUnion (X.2 i) :=
  (vertex_mem_fullSubcomplex_iff _).trans
    (iff_of_eq (congrArg (fun Z : MfldFam n => ∀ i, IsDiscUnion (Z.2 i))
      (OperadicNerve.family_vertex X)))

/-- An oriented manifold lies in the discs exactly when it is a disjoint union of discs. -/
theorem mfldVertex_mem_discOp_iff (M : OrientedMfld n) :
    (mfldVertex M).1 ∈ (discOp n).obj (op ⦋0⦌) ↔ IsDiscUnion M :=
  (vertex_mem_fullSubcomplex_iff _).trans ⟨fun h => h (0 : Fin 1), fun h _ => h⟩

/-- The edge of a morphism between families of disjoint unions of discs is an edge of discs. -/
theorem edge_mem_discOp {X Y : MfldFam n} (F : X ⟶ Y) (hX : ∀ i, IsDiscUnion (X.2 i))
    (hY : ∀ j, IsDiscUnion (Y.2 j)) : OperadicNerve.edge F ∈ (discOp n).obj (op ⦋1⦌) := by
  have key : ∀ Z : MfldFam n, Z = X ∨ Z = Y → ∀ j, IsDiscUnion (Z.2 j) := by
    rintro Z (rfl | rfl) j
    exacts [hX j, hY j]
  exact fun v => key _ (OperadicNerve.family_map_edge F v)

/-- An edge of manifolds with both ends in discs lies in discs. -/
theorem edge_mem_discOp_of_δ (x : (mfldOp n).1 _⦋1⦌)
    (h₁ : (mfldOp n).1.δ 1 x ∈ (discOp n).obj (op ⦋0⦌))
    (h₀ : (mfldOp n).1.δ 0 x ∈ (discOp n).obj (op ⦋0⦌)) : x ∈ (discOp n).obj (op ⦋1⦌) := by
  obtain ⟨X, Y, F, rfl⟩ := OperadicNerve.exists_edge_eq x
  erw [OperadicNerve.δ_one_edge] at h₁
  erw [OperadicNerve.δ_zero_edge] at h₀
  exact edge_mem_discOp F ((vertex_mem_discOp_iff X).1 h₁) ((vertex_mem_discOp_iff Y).1 h₀)

/-- Oriented manifolds, with disjoint union, are a symmetric monoidal ∞-category. -/
theorem isSymmetricMonoidal_mfldOp (n : ℕ) : IsSymmetricMonoidal (mfldOp n).2 :=
  OperadicNerve.isSymmetricMonoidal_proj _ _
    (let ⟨S₀, _, h, hu⟩ := exists_empty n; ⟨S₀, h, hu⟩)
    fun A B => ⟨_, _, _, isBinaryDisjointUnion A B⟩

/-- The discs, with disjoint union, are a symmetric monoidal ∞-category. -/
theorem isSymmetricMonoidal_discOp (n : ℕ) :
    IsSymmetricMonoidal ((discOp n).ι ≫ (mfldOp n).2) :=
  OperadicNerve.isSymmetricMonoidal_memberSubcomplex _ _ IsDiscUnion (exists_empty n)
    exists_sum_of_isDiscUnion

/-- The unit of the discs is the empty manifold. -/
theorem isCoCartesianEdge_discOp_ofEmpty (E : OrientedMfld n) [hE : IsEmpty E.carrier]
    (h : OperadicNerve.edge (OperadicNerve.Fam.Hom.ofEmpty
      (OperadicNerve.Fam.singleObj (points n) continuous_comp E)) ∈
        (discOp n).obj (op ⦋1⦌)) :
    IsCoCartesianEdge ((discOp n).ι ≫ (mfldOp n).2) ⟨_, h⟩ :=
  OperadicNerve.isCoCartesianEdge_memberSubcomplex IsDiscUnion ⟨_, h⟩
    (OperadicNerve.isCoCartesianEdge_edge_of_isEmpty hE
      (fun Z => nonempty_unique_hom_of_isEmpty E Z) _)

/-- The two inclusions in a disjoint union of two disjoint unions of discs are a coCartesian
edge of discs. -/
theorem exists_isCoCartesianEdge_discOp_ofPair (A B : OrientedMfld n) (hA : IsDiscUnion A)
    (hB : IsDiscUnion B) :
    ∃ he : OperadicNerve.edge (OperadicNerve.Fam.Hom.ofPair (U := points n)
        (hC := continuous_comp) (inl A B) (inr A B) (isBinaryDisjointUnion A B).1.1
        (isBinaryDisjointUnion A B).1.2 (isBinaryDisjointUnion A B).2.1) ∈
          (discOp n).obj (op ⦋1⦌),
      IsCoCartesianEdge ((discOp n).ι ≫ (mfldOp n).2) ⟨_, he⟩ :=
  ⟨edge_mem_discOp _ (fun i => by fin_cases i; exacts [hA, hB])
      fun _ => isDiscUnion_tensor hA hB,
    OperadicNerve.isCoCartesianEdge_memberSubcomplex IsDiscUnion ⟨_, _⟩
      (OperadicNerve.isCoCartesianEdge_edge_ofPair (isBinaryDisjointUnion A B))⟩

/-- A coCartesian edge of discs covers its target. -/
theorem exists_nonempty_of_isCoCartesianEdge_discOp {X Y : MfldFam n} (F : X ⟶ Y)
    (hF : OperadicNerve.edge F ∈ (discOp n).obj (op ⦋1⦌))
    (he : IsCoCartesianEdge ((discOp n).ι ≫ (mfldOp n).2) ⟨OperadicNerve.edge F, hF⟩)
    (j : Fin Y.1) (hj : Nonempty (Y.2 j).carrier) :
    ∃ i, OperadicNerve.Fam.Hom.index F i = some j ∧ Nonempty (X.2 i).carrier :=
  have : IsEmpty (𝟙_ (OrientedMfld n)).carrier := inferInstanceAs (IsEmpty Empty)
  OperadicNerve.exists_index_eq_some_of_isCoCartesianEdge (discOp n) F hF he
    (𝟙_ (OrientedMfld n)) this
    (fun M hM =>
      have : IsEmpty M.carrier := hM
      (nonempty_unique_hom_of_isEmpty M _).map fun u => u.default)
    (fun G => edge_mem_discOp G
      ((vertex_mem_discOp_iff X).1 (by
        have h := (discOp n).map (SimplexCategory.δ 1).op hF
        exact (OperadicNerve.δ_one_edge F) ▸ h))
      fun _ => isDiscUnion_of_isEmpty _) j hj

/-- The map to truth values of a property that is inherited along embeddings. -/
abbrev invariantMap (P : OrientedMfld n → Prop)
    (hP : ∀ ⦃M N : OrientedMfld n⦄, (M ⟶ N) → P M → P N) : (mfldOp n).1 ⟶ nerve PropFam.{1} :=
  OperadicNerve.ofInvariant P hP

variable (P : OrientedMfld n → Prop) (hP : ∀ ⦃M N : OrientedMfld n⦄, (M ⟶ N) → P M → P N)

theorem isFramedEnAlgebra_ofInvariant
    (h : ∀ {X Y : MfldFam n} (F : X ⟶ Y) (hF : OperadicNerve.edge F ∈ (discOp n).obj (op ⦋1⦌)),
      IsCoCartesianEdge ((discOp n).ι ≫ (mfldOp n).2) ⟨OperadicNerve.edge F, hF⟩ →
        ∀ j, P (Y.2 j) → ∃ i, OperadicNerve.Fam.Hom.index F i = some j ∧ P (X.2 i)) :
    IsFramedEnAlgebra n PropFam.proj.{1} ((discOp n).ι ≫ invariantMap P hP) := by
  refine ⟨PropFam.isSymmetricMonoidal_proj, ?_, fun e he => ?_⟩
  · rw [Category.assoc]; exact congrArg _ (OperadicNerve.ofInvariant_comp_proj P hP)
  · obtain ⟨e, he'⟩ := e
    obtain ⟨X, Y, F, rfl⟩ := OperadicNerve.exists_edge_eq e
    change IsCoCartesianEdge PropFam.proj ((invariantMap P hP).app _ (OperadicNerve.edge F))
    erw [OperadicNerve.ofInvariant_app_edge]
    exact PropFam.isCoCartesianEdge_of_forall_mem _ fun j hj => h F he' he j hj

/-- The functor between underlying ∞-categories given by a property. -/
abbrev invariantFunctor : (underlying (mfldOp n).2 : SSet.{1}) ⟶
    (underlying PropFam.proj.{1} : SSet.{1}) :=
  underlyingMap (invariantMap P hP) (OperadicNerve.ofInvariant_comp_proj P hP)

theorem val_invariantFunctor_app (M : OrientedMfld n) :
    PropFam.val ((invariantFunctor P hP).app _ (mfldVertex M)) ↔ P M :=
  OperadicNerve.val_ofInvariant_app_pt P hP M _

theorem val_ι₀_discCocone_comp
    (F : (underlying (mfldOp n).2 : SSet.{1}) ⟶ (underlying PropFam.proj.{1} : SSet.{1}))
    (hr : ((discOp n).preimage (underlying (mfldOp n).2).ι).ι ≫ F ≫
      (underlying PropFam.proj.{1}).ι =
        (discOp n).fromPreimage _ ≫ (discOp n).ι ≫ invariantMap P hP)
    (m : (underlying (mfldOp n).2 : SSet.{1}) _⦋0⦌)
    (k : (subcomplexOver (mfldOp n).2 (discOp n) m : SSet.{1}) _⦋0⦌) :
    PropFam.val ((ι₀ ≫ subcomplexOverCocone (mfldOp n).2 (discOp n) m ≫ F).app _ k) ↔
      ∃ i, P ((OperadicNerve.family
        (((discOp n).fromPreimage _ ≫ (discOp n).ι).app _ k)).2 i) := by
  have e' : ((ι₀ ≫ subcomplexOverCocone (mfldOp n).2 (discOp n) m ≫ F).app _ k).1 =
      (invariantMap P hP).app _ (((discOp n).fromPreimage _ ≫ (discOp n).ι).app _ k) :=
    congrArg (fun φ => φ.app (op ⦋0⦌) k) (ι₀_subcomplexOverCocone_comp m hr)
  have hmem := ((ι₀ ≫ subcomplexOverCocone (mfldOp n).2 (discOp n) m ≫ F).app _ k).2
  rw [e'] at hmem
  rw [← OperadicNerve.val_ofInvariant_app P hP _ hmem]
  exact iff_of_eq (congrArg PropFam.val (Subtype.ext e'))

/-- With values in truth values, the factorization homology with coefficients in a property `P`
says that some disjoint union of discs with the property `P` embeds. -/
theorem isFactorizationHomology_ofInvariant_iff
    (F : (underlying (mfldOp n).2 : SSet.{1}) ⟶ (underlying PropFam.proj.{1} : SSet.{1})) :
    IsFactorizationHomology n PropFam.proj ((discOp n).ι ≫ invariantMap P hP) F ↔
      IsFramedEnAlgebra n PropFam.proj ((discOp n).ι ≫ invariantMap P hP) ∧
        ∀ M, PropFam.val (F.app _ (mfldVertex M)) ↔
          ∃ N, IsDiscUnion N ∧ Nonempty (N ⟶ M) ∧ P N := by
  have hpre : ∀ M : OrientedMfld n,
      (∃ (k : (subcomplexOver (mfldOp n).2 (discOp n) (mfldVertex M) : SSet.{1}) _⦋0⦌) (i : _),
        P ((OperadicNerve.family
          (((discOp n).fromPreimage _ ≫ (discOp n).ι).app _ k)).2 i)) ↔
        ∃ N, IsDiscUnion N ∧ Nonempty (N ⟶ M) ∧ P N := fun M =>
    OperadicNerve.exists_vertex_preimage_iff P hinj (discOp n) IsDiscUnion
      (fun v => vertex_mem_fullSubcomplex_iff v) M (mfldVertex M) rfl
  constructor
  · rintro ⟨hA, hr, hc⟩
    refine ⟨hA, fun M => ?_⟩
    obtain ⟨h₁, hsup⟩ := (PropFam.isColimitCocone_iff _ _).1 (hc M)
    rw [← hpre M]
    constructor
    · intro hv
      obtain ⟨k, hk⟩ := hsup hv
      exact ⟨k, (val_ι₀_discCocone_comp P hP F hr _ k).1 hk⟩
    · rintro ⟨k, hk⟩
      exact PropFam.val_of_cocone _ _ h₁ k ((val_ι₀_discCocone_comp P hP F hr _ k).2 hk)
  · rintro ⟨hA, hval⟩
    have hr : ((discOp n).preimage (underlying (mfldOp n).2).ι).ι ≫ F ≫
        (underlying PropFam.proj.{1}).ι =
          (discOp n).fromPreimage _ ≫ (discOp n).ι ≫ invariantMap P hP := by
      have h1 : ((discOp n).preimage (underlying (mfldOp n).2).ι).ι ≫ F =
          ((discOp n).preimage (underlying (mfldOp n).2).ι).ι ≫ invariantFunctor P hP := by
        refine PropFam.hom_ext fun v => ?_
        obtain ⟨N, hN⟩ := exists_eq_mfldVertex v.1
        have hN' : IsDiscUnion N := (mfldVertex_mem_discOp_iff N).1 (hN ▸ v.2)
        change PropFam.val (F.app _ v.1) ↔ PropFam.val ((invariantFunctor P hP).app _ v.1)
        rw [hN, hval N, val_invariantFunctor_app]
        exact ⟨fun ⟨_, _, ⟨g⟩, h⟩ => hP g h, fun h => ⟨N, hN', ⟨𝟙 N⟩, h⟩⟩
      rw [← Category.assoc, h1, Category.assoc]
      exact preimage_ι_comp_underlyingMap _ _
    refine ⟨hA, hr, fun M => (PropFam.isColimitCocone_iff _ _).2 ⟨?_, fun hv => ?_⟩⟩
    · rw [← Category.assoc, ι₁_subcomplexOverCocone, const_comp]
    · obtain ⟨k, hk⟩ := (hpre M).2 ((hval M).1 hv)
      exact ⟨k, (val_ι₀_discCocone_comp P hP F hr _ k).2 hk⟩

/-- The components of oriented manifolds. -/
def components (n : ℕ) : OrientedMfld n ⥤ Type where
  obj M := ConnectedComponents M.carrier
  map {M N} f := ↾f.1.2.1.continuous.connectedComponentsMap
  map_id M := by
    refine ConcreteCategory.hom_ext _ _ fun c => ?_
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rfl
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun c => ?_
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rfl

theorem bijective_components_of_isDisjointUnion {ι : Type} {M : ι → OrientedMfld n}
    {S : OrientedMfld n} {inc : ∀ i, M i ⟶ S} (hS : IsDisjointUnion (points n) M S inc) :
    Function.Bijective fun c : Σ i, ConnectedComponents (M i).carrier =>
      (components n).map (inc c.1) c.2 := by
  obtain ⟨hinj', hdisj, hcover, -, -⟩ := hS
  let h : (Σ i, (M i).carrier) → S.carrier := fun p => (inc p.1).1 p.2
  have hb : Function.Bijective h := by
    refine ⟨?_, fun z => ?_⟩
    · rintro ⟨i, a⟩ ⟨i', a'⟩ haa'
      obtain rfl : i = i' := by
        by_contra hne
        exact Set.disjoint_left.1 (hdisj hne) ⟨a, haa'⟩ ⟨a', rfl⟩
      exact congrArg _ (hinj' i haa')
    · obtain ⟨i, a, ha⟩ := Set.mem_iUnion.1 (hcover.symm ▸ Set.mem_univ z)
      exact ⟨⟨i, a⟩, ha⟩
  let e : (Σ i, (M i).carrier) ≃ₜ S.carrier :=
    (Equiv.ofBijective h hb).toHomeomorphOfContinuousOpen
      (continuous_sigma fun i => (inc i).1.2.1.continuous)
      (isOpenMap_sigma.2 fun i => (inc i).1.2.1.isOpenMap)
  refine ⟨?_, fun c => ?_⟩
  · have hr : Continuous fun z : S.carrier =>
        (Sigma.map id (fun _ => ConnectedComponents.mk) (e.symm z) :
          Σ i, ConnectedComponents (M i).carrier) :=
      (continuous_sigma fun i => continuous_sigmaMk.comp ConnectedComponents.continuous_coe :
        Continuous fun p : Σ i, (M i).carrier =>
          (⟨p.1, ConnectedComponents.mk p.2⟩ : Σ i, ConnectedComponents (M i).carrier)).comp
        e.symm.continuous
    refine Function.LeftInverse.injective (g := hr.connectedComponentsLift) ?_
    rintro ⟨i, c⟩
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    exact congrArg (fun p : Σ i, (M i).carrier =>
      (⟨p.1, ConnectedComponents.mk p.2⟩ : Σ i, ConnectedComponents (M i).carrier))
      (e.symm_apply_apply ⟨i, x⟩)
  · obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨⟨i, a⟩, rfl⟩ := hb.2 z
    exact ⟨⟨i, ConnectedComponents.mk a⟩, rfl⟩

/-- Joined embeddings give the same map of components. -/
theorem components_map_eq_of_path ⦃M N : OrientedMfld n⦄
    (γ : C(stdSimplex ℝ (Fin 2), M ⟶ N)) (t t' : stdSimplex ℝ (Fin 2)) :
    (components n).map (γ t) = (components n).map (γ t') := by
  refine ConcreteCategory.hom_ext _ _ fun c => ?_
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  have : PreconnectedSpace (stdSimplex ℝ (Fin 2)) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_stdSimplex ℝ (Fin 2)).isPreconnected
  have hev : Continuous fun f : M ⟶ N => f.1 x := by
    exact @Continuous.comp _ _ _ _ (SmoothMfld.smoothCompactOpen M.toSmoothMfld N.toSmoothMfld) _
      (fun f : M ⟶ N => ⇑f.1) (fun φ => φ x)
      (SmoothMfld.continuous_eval (M := M.toSmoothMfld) (N := N.toSmoothMfld) x)
      continuous_induced_dom
  have h : Continuous fun t => (ConnectedComponents.mk ((γ t).1 x) :
      ConnectedComponents N.carrier) :=
    ConnectedComponents.continuous_coe.comp (hev.comp γ.continuous)
  exact (isPreconnected_range h).subsingleton ⟨t, rfl⟩ ⟨t', rfl⟩

variable (n) in
theorem isConstantOnEdges_components :
    CoherentNerve.IsConstantOnEdges
      (OperadicNerve.Fam.typeFunctor (U := points n) (hC := continuous_comp) (components n)) :=
  OperadicNerve.Fam.isConstantOnEdges_typeFunctor _ components_map_eq_of_path

/-- The map to sets with the cartesian product of a commutative monoid `A`: a family of
manifolds goes to the family of the finitely supported functions to `A` on their components. -/
def monoidMap (n : ℕ) (A : Type) [AddCommMonoid A] : (mfldOp n).1 ⟶ nerve TypeProd :=
  OperadicNerve.toNerve (isConstantOnEdges_components n) ≫ nerveMap (TypeProd.free A)

theorem monoidMap_comp_proj (A : Type) [AddCommMonoid A] :
    monoidMap n A ≫ TypeProd.proj = (mfldOp n).2 :=
  rfl

theorem monoidMap_app_mfldVertex (A : Type) [AddCommMonoid A] (M : OrientedMfld n) :
    (monoidMap n A).app _ (mfldVertex M).1 =
      nerveEquiv.symm (TypeProd.single.obj (ConnectedComponents M.carrier →₀ A)) :=
  (congrArg (fun x => (nerveMap (TypeProd.free A)).app (op ⦋0⦌) x)
    (OperadicNerve.toNerve_app_vertex (isConstantOnEdges_components n) _)).trans
      (ComposableArrows.ext₀ rfl)

/-- A commutative monoid is a framed `E_n`-algebra in sets. -/
theorem isFramedEnAlgebra_monoidMap (n : ℕ) (A : Type) [AddCommMonoid A] :
    IsFramedEnAlgebra n TypeProd.proj ((discOp n).ι ≫ monoidMap n A) := by
  refine ⟨TypeProd.isSymmetricMonoidal_proj, ?_, fun e he => ?_⟩
  · rw [Category.assoc, monoidMap_comp_proj]
  · exact (TypeProd.isSymMonFunctor_nerveMap_free A).2 _
      (OperadicNerve.isCoCartesianEdge_toNerve_typeFunctor (components n)
        (isConstantOnEdges_components n) IsDiscUnion (exists_empty n) exists_sum_of_isDiscUnion
        (fun _ _ _ _ hS => bijective_components_of_isDisjointUnion hS) e he)

/-- The functor constant at the one-point set, the unit of sets with products. -/
def unitMapMfld (n : ℕ) : (mfldOp n).1 ⟶ nerve TypeProd :=
  (mfldOp n).2 ≫ TypeProd.unitMap

theorem unitMapMfld_comp_proj (n : ℕ) : unitMapMfld n ≫ TypeProd.proj = (mfldOp n).2 := by
  unfold unitMapMfld
  rw [Category.assoc, TypeProd.unitMap_comp_proj, Category.comp_id]

/-- The functor constant at the one-point set is the factorization homology of the unit
algebra. -/
theorem isFactorizationHomology_unit (n : ℕ) :
    IsFactorizationHomology n TypeProd.proj ((discOp n).ι ≫ unitMapMfld n)
      (underlyingMap (unitMapMfld n) (unitMapMfld_comp_proj n)) := by
  have hA : IsFramedEnAlgebra n TypeProd.proj ((discOp n).ι ≫ unitMapMfld n) :=
    ⟨TypeProd.isSymmetricMonoidal_proj, by rw [Category.assoc, unitMapMfld_comp_proj],
      fun _ _ => TypeProd.isCoCartesianEdge_unitMap _⟩
  refine ⟨hA, preimage_ι_comp_underlyingMap _ _, fun M => ?_⟩
  have hy : underlyingMap (unitMapMfld n) (unitMapMfld_comp_proj n) =
      const (TypeProd.underlyingIso.hom.app _ (nerveEquiv.symm PUnit)) := by
    rw [← cancel_mono (underlying TypeProd.proj).ι, underlyingMap_ι, const_comp]
    unfold unitMapMfld
    rw [← Category.assoc, fibre_ι_comp, const_comp]
    exact congrArg const TypeProd.unitMap_app_pt_one
  rw [hy, comp_const, const_app_vertex]
  refine (isColimitCocone_comp_iso_iff TypeProd.underlyingIso.inv _ _).1 ?_
  rw [const_comp]
  obtain ⟨S₀, hS₀, he, hu⟩ := exists_empty n
  obtain ⟨k₀, hk⟩ := OperadicNerve.exists_forall_nonempty_edge_subcomplexOver hinj (discOp n)
    edge_mem_discOp_of_δ S₀ ((vertex_mem_fullSubcomplex_iff _).2 fun _ => hS₀) hu M
    (mfldVertex M) rfl
  exact isColimitCocone_const_nerve.{0, 1} _ k₀ hk

end OrientedMfld
