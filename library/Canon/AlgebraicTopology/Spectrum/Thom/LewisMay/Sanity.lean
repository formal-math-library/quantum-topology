import Canon.AlgebraicTopology.Spectrum.Thom.LewisMay
import Canon.AlgebraicTopology.HomologyTheory.EilenbergSteenrod

universe u

open CategoryTheory Limits Opposite Simplicial OnePoint

namespace MulAction

variable (M : Type u) [Monoid M] [TopologicalSpace M] (X : Type u) [MulAction M X]
  [TopologicalSpace X]

omit [TopologicalSpace M] in
/-- `B_0(∗, M, ∗)` is a single point: `BF(V)` has one vertex. -/
theorem barSimplices_zero_subsingleton : Subsingleton (barSimplices M PUnit.{u + 1} 0) :=
  ⟨fun p q => by
    apply Subtype.ext; apply Prod.ext
    · funext i j
      have hji : j ≤ i :=
        le_of_eq (Fin.ext ((Nat.lt_one_iff.1 j.2).trans (Nat.lt_one_iff.1 i.2).symm))
      exact (p.2.1 i j hji).trans (q.2.1 i j hji).symm
    · exact funext fun _ => Subsingleton.elim _ _⟩

/-- The inner face `d₁ : B₂(∗, M, X) → B₁(∗, M, X)` multiplies `m₀₁ * m₁₂`, in this order. -/
theorem barSimplicial_δ_one (p : (barSimplicial M X) _⦋2⦌) :
    ((barSimplicial M X).δ 1 p).1.1 0 1 = p.1.1 0 1 * p.1.1 1 2 :=
  (p.2.2.1 0 1 2 (by decide) (by decide)).symm

/-- The last face `d₁ : B₁(∗, M, X) → B₀(∗, M, X) = X` is the action `(m, x) ↦ m • x`. -/
theorem barSimplicial_δ_last (p : (barSimplicial M X) _⦋1⦌) :
    ((barSimplicial M X).δ 1 p).1.2 0 = p.1.1 0 1 • p.1.2 1 :=
  (p.2.2.2 0 1 (by decide)).symm

end MulAction

/-- In `Y/A` every point of `A` is the basepoint. -/
theorem TopCat.collapse_mk_of_mem (Y : TopCat.{u}) (A : Set Y) (y : Y) (hy : y ∈ A) :
    (Quot.mk _ (.inl y) : (Y.collapse A).right) = (Y.collapse A).pt :=
  Quot.sound ⟨y, hy, rfl, rfl⟩

/-- In `Y/A` a point outside `A` is not the basepoint (so `Y/∅ = Y₊`). -/
theorem TopCat.collapse_mk_ne_of_notMem (Y : TopCat.{u}) (A : Set Y) (y : Y) (hy : y ∉ A) :
    (Quot.mk _ (.inl y) : (Y.collapse A).right) ≠ (Y.collapse A).pt := fun h =>
  hy ((congrArg (Quot.lift (Sum.elim (· ∈ A) fun _ => True) fun _ _ ⟨_, hy', ha, hb⟩ => by
    subst ha hb; exact eq_true hy') h).mpr True.intro)

/-- `Y/A` is `X₊/A₊` of `TopPair.plusQuotient` for the pair `(Y, A)`, as a based space. -/
theorem TopCat.collapse_homeomorph_plusQuotient (Y : TopCat.{u}) (A : Set Y) :
    ∃ e : (Y.collapse A).right ≃ₜ (TopPair.plusQuotient.obj (TopPair.ofSubset A)).right,
      e (Y.collapse A).pt = (TopPair.plusQuotient.obj (TopPair.ofSubset A)).pt :=
  ⟨{ toFun := Quot.lift (Quot.mk _) (by
        rintro _ _ ⟨y, hy, rfl, rfl⟩
        exact Quot.sound ⟨.inl ⟨⟨y, hy⟩, rfl⟩, .inr rfl⟩)
     invFun := Quot.lift (Quot.mk _) (by
        have hA (x : Y ⊕ PUnit.{u + 1}) (hx : x ∈ TopPair.plusSet (TopPair.ofSubset A)) :
            (Quot.mk _ x : (Y.collapse A).right) = (Y.collapse A).pt := by
          rcases hx with ⟨a, rfl⟩ | rfl
          · exact Quot.sound ⟨a.1, a.2, rfl, rfl⟩
          · rfl
        rintro a b ⟨ha, hb⟩
        exact (hA a ha).trans (hA b hb).symm)
     left_inv := fun x => by
       obtain ⟨x, rfl⟩ := Quot.exists_rep x
       rfl
     right_inv := fun x => by
       obtain ⟨x, rfl⟩ := Quot.exists_rep x
       rfl
     continuous_toFun := continuous_quot_lift _ continuous_quot_mk
     continuous_invFun := continuous_quot_lift _ continuous_quot_mk }, rfl⟩

namespace SphereUnitsMonoidFCP

variable (T : SphereUnitsMonoidFCP.{u}) {V U : LinearIsometryCat.{u}} [FiniteDimensional ℝ V]
  {X : TopCat.{u}} (f : X ⟶ T.classifyingSpaceFunctor.obj U) (i : V ⟶ U)

/-- Every `x ∈ F(V)` fixes the basepoint `∞` of `S^V`. -/
theorem smul_infty (x : T.fcp.toFunctor.obj V) : x • (∞ : OnePoint V) = ∞ := by
  obtain ⟨e, he⟩ := (T.levelHomeomorph V inferInstance x).2
  exact (congrArg (fun g : C(OnePoint V, OnePoint V) => g ∞) he).symm.trans e.toFun.2

/-- The point of `T(V)` corresponding to `f ∈ F(V)` acts on `S^V` as `f` (so the action is not
trivial once `F(V)` is). -/
theorem levelHomeomorph_symm_smul (f : SphereSelfEquiv V) (s : OnePoint V) :
    (T.levelHomeomorph V inferInstance).symm f • s = f.1 s := by
  show (T.levelHomeomorph V inferInstance ((T.levelHomeomorph V inferInstance).symm f)).1 s = _
  rw [Homeomorph.apply_symm_apply]

/-- `π_V ∘ s_V = id_{BF(V)}`: the basepoint section is a section of `π_V`. -/
theorem universalSection_comp_universalProj :
    T.universalSection V ≫ T.universalProj V = 𝟙 _ := by
  refine (SimplicialObject.geometricRealization.map_comp _ _).symm.trans
    ((congrArg SimplicialObject.geometricRealization.map (NatTrans.ext (funext fun _ =>
      TopCat.ext fun p => ?_))).trans (SimplicialObject.geometricRealization.map_id _))
  rfl

omit [FiniteDimensional ℝ V] in
/-- The image of `X(V) → X` is `f⁻¹(BF(V))`, the preimage of the image of `BF(i)`. -/
theorem filtration_range :
    Set.range (fun p : T.filtration f i => p.1.1) =
      f ⁻¹' Set.range (T.classifyingSpaceFunctor.map i) := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p.1.2, p.2.symm⟩
  · rintro ⟨b, hb⟩
    exact ⟨⟨(x, b), hb.symm⟩, rfl⟩

omit [FiniteDimensional ℝ V] in
/-- If `BF(i)` is injective, `X(V) → X` is injective (`X(V)` is a subspace of `X`). -/
theorem filtration_fst_injective (hi : Function.Injective (T.classifyingSpaceFunctor.map i)) :
    Function.Injective fun p : T.filtration f i => p.1.1 := by
  intro p q h
  apply Subtype.ext
  exact Prod.ext h (hi (p.2.symm.trans ((congrArg f h).trans q.2)))

/-- The trivial case `V = U`, `i = 𝟙 U`: `X(U) ≅ X` via the projection `(x, b) ↦ x`. -/
theorem filtration_id_homeomorph : ∃ e : T.filtration f (𝟙 U) ≃ₜ X, ∀ p, e p = p.1.1 := by
  have hid (b) : T.classifyingSpaceFunctor.map (𝟙 U) b = b :=
    ConcreteCategory.congr_hom (T.classifyingSpaceFunctor.map_id U) b
  refine ⟨{ toFun := fun p => p.1.1
            invFun := fun x => ⟨(x, f x), (hid _).symm⟩
            left_inv := fun p => Subtype.ext (Prod.ext rfl (p.2.trans (hid _)))
            right_inv := fun _ => rfl
            continuous_toFun := by fun_prop
            continuous_invFun := by
              exact (continuous_id.prodMk f.hom.continuous).subtype_mk _ }, fun _ => rfl⟩

/-- Universal property of `Z(V)`: a point of `X(V)` and a point of `EF(V)` over the same point of
`BF(V)` determine a unique point of `Z(V)`. -/
theorem filtrationPullback_existsUnique (y : T.filtration f i) (e : T.universalSpace V)
    (h : y.1.2 = T.universalProj V e) :
    ∃! z : T.filtrationPullback f i, z.1.1 = y ∧ z.1.2 = e :=
  ⟨⟨(y, e), h⟩, ⟨rfl, rfl⟩, fun z hz => by
    apply Subtype.ext
    exact Prod.ext hz.1 hz.2⟩

/-- `Z(V) → X(V)` has the section `y ↦ (y, s_V(pr y))`, since `π_V ∘ s_V = id`. -/
theorem filtrationPullback_section (y : T.filtration f i) :
    ∃ z : T.filtrationPullback f i, z.1.1 = y ∧ z.1.2 = T.universalSection V y.1.2 :=
  ⟨⟨(y, T.universalSection V y.1.2),
    (ConcreteCategory.congr_hom (T.universalSection_comp_universalProj) y.1.2).symm⟩, rfl, rfl⟩

/-- Over the empty space `Z(V)` is empty. -/
theorem filtrationPullback_isEmpty [IsEmpty X] : IsEmpty (T.filtrationPullback f i) :=
  ⟨fun z => isEmptyElim z.1.1.1.1⟩

/-- In `TF(V)` the points `(y, s_V(pr y))` of the section are collapsed to the basepoint. -/
theorem thomSpace_section (z : T.filtrationPullback f i)
    (hz : z.1.2 = T.universalSection V z.1.1.1.2) :
    (Quot.mk _ (.inl z) : (T.thomSpace f i).right) = (T.thomSpace f i).pt :=
  Quot.sound ⟨z, hz, rfl, rfl⟩

/-- The Thom space over the empty space is a point (`Z(V) = ∅`, `∅₊ = ∗`). -/
theorem thomSpace_subsingleton [IsEmpty X] : Subsingleton (T.thomSpace f i).right :=
  ⟨fun a b => by
    obtain ⟨a | a, rfl⟩ := Quot.exists_rep a
    · exact isEmptyElim a.1.1.1.1
    obtain ⟨b | b, rfl⟩ := Quot.exists_rep b
    · exact isEmptyElim b.1.1.1.1
    rfl⟩

/-- In `MF(V) = S^V/F(V)` the section `s_V(BF(V))` is collapsed to the basepoint. -/
theorem sphereQuotient_section (b : T.classifyingSpaceFunctor.obj V) :
    (Quot.mk _ (.inl (T.universalSection V b)) : (T.sphereQuotient V).right) =
      (T.sphereQuotient V).pt :=
  Quot.sound ⟨_, ⟨b, rfl⟩, rfl, rfl⟩

end SphereUnitsMonoidFCP

namespace SphereUnitsMonoidFCP

open LinearIsometryCat

variable (T : SphereUnitsMonoidFCP.{u}) {U : LinearIsometryCat.{u}} {V W : Submodule ℝ U}

/-- The structure maps of `TF` lie over `X`: `π_W ∘ B(∗, T(j), σ) = BF(j) ∘ π_V ∘ pr₁`. -/
theorem universalProj_sphereBarProd (h : V ≤ W) [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (e : T.universalSpace (ofSubmodule U V)) (a : OnePoint ↥(W ⊓ Vᗮ)) :
    T.universalProj (ofSubmodule U W) (T.sphereBarProd h (e, a)) =
      T.classifyingSpaceFunctor.map (ofSubmoduleInclusion U h)
        (T.universalProj (ofSubmodule U V) e) := by
  have hι (Y : SimplicialObject TopCat.{u}) (e : SimplicialObject.geometricRealization.obj Y) :
      ∃ n p, coend.ι ((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj Y) n p =
        e := by
    obtain ⟨j, y, rfl⟩ := Concrete.colimit_exists_rep _ e
    rcases j with a | b
    · exact ⟨_, _, (ConcreteCategory.congr_hom
        (colimit.w _ (WalkingMultispan.Hom.fst a)) y).trans rfl⟩
    · exact ⟨b, y, rfl⟩
  have hmap {Y Y' : SimplicialObject TopCat.{u}} (g : Y ⟶ Y') (n : SimplexCategory)
      (p : (((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj Y).obj
        (op n)).obj n) :
      SimplicialObject.geometricRealization.map g
          (coend.ι ((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj Y) n p) =
        coend.ι ((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj Y') n
          (g.app (op n) p.1, p.2) :=
    ConcreteCategory.congr_hom
      (coend.ι_map ((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).map g) n) p
  have hprod {P Q R S K : Type u} [Monoid P] [MulAction P Q] [TopologicalSpace P]
      [TopologicalSpace Q] [Monoid R] [MulAction R S] [TopologicalSpace R] [TopologicalSpace S]
      [TopologicalSpace K] [LocallyCompactSpace K] (φ : P →* R) (g : C(Q × K, S))
      (hg : ∀ (m : P) (x : Q) (k : K), g (m • x, k) = φ m • g (x, k)) (hφ : Continuous φ)
      (n : SimplexCategory) (p : (((SimplexCategory.realizationBifunctor
        (𝟭 SimplexCategory)).obj (MulAction.barSimplicial P Q)).obj (op n)).obj n) (k : K) :
      MulAction.barRealizationProd φ g hg hφ (coend.ι ((SimplexCategory.realizationBifunctor
        (𝟭 SimplexCategory)).obj (MulAction.barSimplicial P Q)) n p, k) =
        coend.ι ((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj
          (MulAction.barSimplicial R S)) n (MulAction.barProdMap φ g hg hφ (op n) (p.1, k), p.2) :=
    congrArg (fun ψ : C(K, SimplicialObject.geometricRealization.obj
        (MulAction.barSimplicial R S)) => ψ k)
      (ConcreteCategory.congr_hom (coend.ι_desc _ _ n :
        coend.ι _ n ≫ MulAction.barRealizationCurry φ g hg hφ = _) p)
  obtain ⟨n, p, rfl⟩ := hι _ e
  refine (congrArg (T.universalProj _) (hprod _ _ _ _ n p a)).trans ?_
  refine (hmap _ n _).trans ?_
  refine Eq.trans ?_ (congrArg (T.classifyingSpaceFunctor.map _) (hmap _ n p)).symm
  refine Eq.trans ?_ (hmap _ n _).symm
  rfl

/-- `B(∗, T(j), σ)(s_V(b), a) = s_W(BF(j) b)`: `σ(∞, a) = ∞`, so the structure maps of `TF`
send the collapsed section to the collapsed section. -/
theorem sphereBarProd_universalSection (h : V ≤ W) [FiniteDimensional ℝ V]
    [FiniteDimensional ℝ W] (b : T.classifyingSpaceFunctor.obj (ofSubmodule U V))
    (a : OnePoint ↥(W ⊓ Vᗮ)) :
    T.sphereBarProd h (T.universalSection (ofSubmodule U V) b, a) =
      T.universalSection (ofSubmodule U W)
        (T.classifyingSpaceFunctor.map (ofSubmoduleInclusion U h) b) := by
  have hι (Y : SimplicialObject TopCat.{u}) (e : SimplicialObject.geometricRealization.obj Y) :
      ∃ n p, coend.ι ((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj Y) n p =
        e := by
    obtain ⟨j, y, rfl⟩ := Concrete.colimit_exists_rep _ e
    rcases j with a | b
    · exact ⟨_, _, (ConcreteCategory.congr_hom
        (colimit.w _ (WalkingMultispan.Hom.fst a)) y).trans rfl⟩
    · exact ⟨b, y, rfl⟩
  have hmap {Y Y' : SimplicialObject TopCat.{u}} (g : Y ⟶ Y') (n : SimplexCategory)
      (p : (((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj Y).obj
        (op n)).obj n) :
      SimplicialObject.geometricRealization.map g
          (coend.ι ((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj Y) n p) =
        coend.ι ((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj Y') n
          (g.app (op n) p.1, p.2) :=
    ConcreteCategory.congr_hom
      (coend.ι_map ((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).map g) n) p
  have hprod {P Q R S K : Type u} [Monoid P] [MulAction P Q] [TopologicalSpace P]
      [TopologicalSpace Q] [Monoid R] [MulAction R S] [TopologicalSpace R] [TopologicalSpace S]
      [TopologicalSpace K] [LocallyCompactSpace K] (φ : P →* R) (g : C(Q × K, S))
      (hg : ∀ (m : P) (x : Q) (k : K), g (m • x, k) = φ m • g (x, k)) (hφ : Continuous φ)
      (n : SimplexCategory) (p : (((SimplexCategory.realizationBifunctor
        (𝟭 SimplexCategory)).obj (MulAction.barSimplicial P Q)).obj (op n)).obj n) (k : K) :
      MulAction.barRealizationProd φ g hg hφ (coend.ι ((SimplexCategory.realizationBifunctor
        (𝟭 SimplexCategory)).obj (MulAction.barSimplicial P Q)) n p, k) =
        coend.ι ((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj
          (MulAction.barSimplicial R S)) n (MulAction.barProdMap φ g hg hφ (op n) (p.1, k), p.2) :=
    congrArg (fun ψ : C(K, SimplicialObject.geometricRealization.obj
        (MulAction.barSimplicial R S)) => ψ k)
      (ConcreteCategory.congr_hom (coend.ι_desc _ _ n :
        coend.ι _ n ≫ MulAction.barRealizationCurry φ g hg hφ = _) p)
  obtain ⟨n, p, rfl⟩ := hι _ b
  refine (congrArg (fun e => T.sphereBarProd h (e, a)) (hmap _ n p)).trans ?_
  refine (hprod _ _ _ _ n _ a).trans ?_
  refine Eq.trans ?_ (congrArg (T.universalSection _) (hmap _ n p)).symm
  refine Eq.trans ?_ (hmap _ n _).symm
  refine congrArg (fun q => coend.ι ((SimplexCategory.realizationBifunctor.{u}
      (𝟭 SimplexCategory)).obj (MulAction.barSimplicial _ _)) n (q, p.2))
    (Subtype.ext (Prod.ext rfl (funext fun _ => ?_)))
  induction a using OnePoint.rec <;> rfl

/-- `B(∗, T(j), σ)(e, ∞) = s_W(BF(j)(π_V e))`: `σ(s, ∞) = ∞`, so `∞ ∈ S^{W-V}` sends `TF(V)` to
the collapsed section of `TF(W)`. -/
theorem sphereBarProd_infty (h : V ≤ W) [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (e : T.universalSpace (ofSubmodule U V)) :
    T.sphereBarProd h (e, ∞) = T.universalSection (ofSubmodule U W)
      (T.classifyingSpaceFunctor.map (ofSubmoduleInclusion U h)
        (T.universalProj (ofSubmodule U V) e)) := by
  have hι (Y : SimplicialObject TopCat.{u}) (e : SimplicialObject.geometricRealization.obj Y) :
      ∃ n p, coend.ι ((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj Y) n p =
        e := by
    obtain ⟨j, y, rfl⟩ := Concrete.colimit_exists_rep _ e
    rcases j with a | b
    · exact ⟨_, _, (ConcreteCategory.congr_hom
        (colimit.w _ (WalkingMultispan.Hom.fst a)) y).trans rfl⟩
    · exact ⟨b, y, rfl⟩
  have hmap {Y Y' : SimplicialObject TopCat.{u}} (g : Y ⟶ Y') (n : SimplexCategory)
      (p : (((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj Y).obj
        (op n)).obj n) :
      SimplicialObject.geometricRealization.map g
          (coend.ι ((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj Y) n p) =
        coend.ι ((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj Y') n
          (g.app (op n) p.1, p.2) :=
    ConcreteCategory.congr_hom
      (coend.ι_map ((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).map g) n) p
  have hprod {P Q R S K : Type u} [Monoid P] [MulAction P Q] [TopologicalSpace P]
      [TopologicalSpace Q] [Monoid R] [MulAction R S] [TopologicalSpace R] [TopologicalSpace S]
      [TopologicalSpace K] [LocallyCompactSpace K] (φ : P →* R) (g : C(Q × K, S))
      (hg : ∀ (m : P) (x : Q) (k : K), g (m • x, k) = φ m • g (x, k)) (hφ : Continuous φ)
      (n : SimplexCategory) (p : (((SimplexCategory.realizationBifunctor
        (𝟭 SimplexCategory)).obj (MulAction.barSimplicial P Q)).obj (op n)).obj n) (k : K) :
      MulAction.barRealizationProd φ g hg hφ (coend.ι ((SimplexCategory.realizationBifunctor
        (𝟭 SimplexCategory)).obj (MulAction.barSimplicial P Q)) n p, k) =
        coend.ι ((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj
          (MulAction.barSimplicial R S)) n (MulAction.barProdMap φ g hg hφ (op n) (p.1, k), p.2) :=
    congrArg (fun ψ : C(K, SimplicialObject.geometricRealization.obj
        (MulAction.barSimplicial R S)) => ψ k)
      (ConcreteCategory.congr_hom (coend.ι_desc _ _ n :
        coend.ι _ n ≫ MulAction.barRealizationCurry φ g hg hφ = _) p)
  obtain ⟨n, p, rfl⟩ := hι _ e
  refine (hprod _ _ _ _ n p ∞).trans ?_
  refine Eq.trans ?_ (congrArg (T.universalSection _) (congrArg (T.classifyingSpaceFunctor.map _)
    (hmap _ n p))).symm
  refine Eq.trans ?_ (congrArg (T.universalSection _) (hmap _ n _)).symm
  refine Eq.trans ?_ (hmap _ n _).symm
  rfl

/-- `B(∗, T(id), σ)(e, 0) = e` for `V = W`: `σ(s, 0) = s` on `S^V × S⁰`. -/
theorem sphereBarProd_self_zero [FiniteDimensional ℝ V] (e : T.universalSpace (ofSubmodule U V)) :
    T.sphereBarProd (le_refl V) (e, ((0 : ↥(V ⊓ Vᗮ)) : OnePoint ↥(V ⊓ Vᗮ))) = e := by
  have hι (Y : SimplicialObject TopCat.{u}) (e : SimplicialObject.geometricRealization.obj Y) :
      ∃ n p, coend.ι ((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj Y) n p =
        e := by
    obtain ⟨j, y, rfl⟩ := Concrete.colimit_exists_rep _ e
    rcases j with a | b
    · exact ⟨_, _, (ConcreteCategory.congr_hom
        (colimit.w _ (WalkingMultispan.Hom.fst a)) y).trans rfl⟩
    · exact ⟨b, y, rfl⟩
  have hprod {P Q R S K : Type u} [Monoid P] [MulAction P Q] [TopologicalSpace P]
      [TopologicalSpace Q] [Monoid R] [MulAction R S] [TopologicalSpace R] [TopologicalSpace S]
      [TopologicalSpace K] [LocallyCompactSpace K] (φ : P →* R) (g : C(Q × K, S))
      (hg : ∀ (m : P) (x : Q) (k : K), g (m • x, k) = φ m • g (x, k)) (hφ : Continuous φ)
      (n : SimplexCategory) (p : (((SimplexCategory.realizationBifunctor
        (𝟭 SimplexCategory)).obj (MulAction.barSimplicial P Q)).obj (op n)).obj n) (k : K) :
      MulAction.barRealizationProd φ g hg hφ (coend.ι ((SimplexCategory.realizationBifunctor
        (𝟭 SimplexCategory)).obj (MulAction.barSimplicial P Q)) n p, k) =
        coend.ι ((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj
          (MulAction.barSimplicial R S)) n (MulAction.barProdMap φ g hg hφ (op n) (p.1, k), p.2) :=
    congrArg (fun ψ : C(K, SimplicialObject.geometricRealization.obj
        (MulAction.barSimplicial R S)) => ψ k)
      (ConcreteCategory.congr_hom (coend.ι_desc _ _ n :
        coend.ι _ n ≫ MulAction.barRealizationCurry φ g hg hφ = _) p)
  obtain ⟨n, p, rfl⟩ := hι _ e
  refine (hprod _ _ _ _ n p _).trans
    (congrArg (fun q => coend.ι ((SimplexCategory.realizationBifunctor.{u}
      (𝟭 SimplexCategory)).obj (MulAction.barSimplicial _ _)) n (q, p.2))
      (Subtype.ext (Prod.ext (funext₂ fun i j => ?_) (funext fun i => ?_))))
  · exact (congrArg (fun φ => (T.fcp.toFunctor.map φ).hom (p.1.1.1 i j))
      (Hom.ext (LinearIsometry.ext fun _ => rfl) : ofSubmoduleInclusion U (le_refl V) = 𝟙 _)).trans
      (ConcreteCategory.congr_hom (T.fcp.toFunctor.map_id _) _)
  · change sphereSum (le_refl V) (p.1.1.2 i, _) = p.1.1.2 i
    generalize p.1.1.2 i = s
    induction s using OnePoint.rec with
    | infty => rfl
    | coe v => exact congrArg OnePoint.some (Subtype.ext (add_zero v.1))

/-- `B(∗, T(j₂₃), σ)(B(∗, T(j₁₂), σ)(e, a), b) = B(∗, T(j₁₃), σ)(e, a + b)`: `σ` is
associative. -/
theorem sphereBarProd_sphereBarProd {V₁ V₂ V₃ : Submodule ℝ U} [FiniteDimensional ℝ V₁]
    [FiniteDimensional ℝ V₂] [FiniteDimensional ℝ V₃] (h₁₂ : V₁ ≤ V₂) (h₂₃ : V₂ ≤ V₃)
    (e : T.universalSpace (ofSubmodule U V₁)) (a : ↥(V₂ ⊓ V₁ᗮ)) (b : ↥(V₃ ⊓ V₂ᗮ)) :
    T.sphereBarProd h₂₃ (T.sphereBarProd h₁₂ (e, a), b) =
      T.sphereBarProd (h₁₂.trans h₂₃) (e, (⟨a + b, add_mem (h₂₃ a.2.1) b.2.1,
        add_mem a.2.2 (Submodule.orthogonal_le h₁₂ b.2.2)⟩ : ↥(V₃ ⊓ V₁ᗮ))) := by
  have hι (Y : SimplicialObject TopCat.{u}) (e : SimplicialObject.geometricRealization.obj Y) :
      ∃ n p, coend.ι ((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj Y) n p =
        e := by
    obtain ⟨j, y, rfl⟩ := Concrete.colimit_exists_rep _ e
    rcases j with a | b
    · exact ⟨_, _, (ConcreteCategory.congr_hom
        (colimit.w _ (WalkingMultispan.Hom.fst a)) y).trans rfl⟩
    · exact ⟨b, y, rfl⟩
  have hprod {P Q R S K : Type u} [Monoid P] [MulAction P Q] [TopologicalSpace P]
      [TopologicalSpace Q] [Monoid R] [MulAction R S] [TopologicalSpace R] [TopologicalSpace S]
      [TopologicalSpace K] [LocallyCompactSpace K] (φ : P →* R) (g : C(Q × K, S))
      (hg : ∀ (m : P) (x : Q) (k : K), g (m • x, k) = φ m • g (x, k)) (hφ : Continuous φ)
      (n : SimplexCategory) (p : (((SimplexCategory.realizationBifunctor
        (𝟭 SimplexCategory)).obj (MulAction.barSimplicial P Q)).obj (op n)).obj n) (k : K) :
      MulAction.barRealizationProd φ g hg hφ (coend.ι ((SimplexCategory.realizationBifunctor
        (𝟭 SimplexCategory)).obj (MulAction.barSimplicial P Q)) n p, k) =
        coend.ι ((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj
          (MulAction.barSimplicial R S)) n (MulAction.barProdMap φ g hg hφ (op n) (p.1, k), p.2) :=
    congrArg (fun ψ : C(K, SimplicialObject.geometricRealization.obj
        (MulAction.barSimplicial R S)) => ψ k)
      (ConcreteCategory.congr_hom (coend.ι_desc _ _ n :
        coend.ι _ n ≫ MulAction.barRealizationCurry φ g hg hφ = _) p)
  obtain ⟨n, p, rfl⟩ := hι _ e
  refine (congrArg (fun e => T.sphereBarProd h₂₃ (e, b)) (hprod _ _ _ _ n p _)).trans ?_
  refine (hprod _ _ _ _ n _ _).trans ?_
  refine Eq.trans ?_ (hprod _ _ _ _ n p _).symm
  refine congrArg (fun q => coend.ι ((SimplexCategory.realizationBifunctor.{u}
      (𝟭 SimplexCategory)).obj (MulAction.barSimplicial _ _)) n (q, p.2))
    (Subtype.ext (Prod.ext (funext₂ fun i j => ?_) (funext fun i => ?_)))
  · exact (ConcreteCategory.congr_hom (T.fcp.toFunctor.map_comp _ _) _).symm.trans
      (congrArg (fun φ => (T.fcp.toFunctor.map φ).hom (p.1.1.1 i j))
        (Hom.ext (LinearIsometry.ext fun _ => rfl)))
  · change sphereSum h₂₃ (sphereSum h₁₂ (p.1.1.2 i, _), _) = sphereSum _ (p.1.1.2 i, _)
    generalize p.1.1.2 i = s
    induction s using OnePoint.rec with
    | infty => rfl
    | coe v => exact congrArg OnePoint.some (Subtype.ext (add_assoc v.1 a.1 b.1))

variable {X : TopCat.{u}} (f : X ⟶ T.classifyingSpaceFunctor.obj U)
  (A : CoordinateFree.IndexingSet U)

/-- Over the empty space every level `TF(V)` of the Thom prespectrum is a point. -/
theorem thomPrespectrum_space_subsingleton [IsEmpty X] (V : A) :
    Subsingleton ((T.thomPrespectrum f A).space V) :=
  T.thomSpace_subsingleton f _

/-- Over the empty space the Thom spectrum is trivial: `TF = ∗`, so every level of `MF = ℓ(∗)` is a
point (the identity of `MF` and the constant map agree after the unit `η`). -/
theorem ThomSpectrum.subsingleton_of_isEmpty [IsEmpty X] (M : T.ThomSpectrum f A) (V : A) :
    Subsingleton (M.spectrum.obj.space V) := by
  let c : M.spectrum ⟶ M.spectrum :=
    ObjectProperty.homMk (CoordinateFree.Prespectrum.constHom _ _)
  have hc : c = 𝟙 _ := (M.universal M.spectrum).1 <| CoordinateFree.Prespectrum.Hom.ext <|
    funext fun W => ContinuousMap.ext fun x => by
      have := T.thomPrespectrum_space_subsingleton f A W
      change M.spectrum.obj.base W = M.unit.map W x
      exact (M.unit.map_base W).symm.trans (congrArg (M.unit.map W) (Subsingleton.elim _ _))
  have hbase (y : M.spectrum.obj.space V) : y = M.spectrum.obj.base V :=
    (congrArg (fun g : M.spectrum ⟶ M.spectrum => g.hom.map V y) hc).symm
  exact ⟨fun y y' => (hbase y).trans (hbase y').symm⟩

/-- `MF` is unique: any two Thom spectra of `f` are isomorphic compatibly with the units. -/
theorem ThomSpectrum.exists_iso (M M' : T.ThomSpectrum f A) :
    ∃ e : M.spectrum ≅ M'.spectrum, M.unit ≫ e.hom.hom = M'.unit := by
  obtain ⟨g, hg : M.unit ≫ g.hom = M'.unit⟩ := (M.universal M'.spectrum).2 M'.unit
  obtain ⟨g', hg' : M'.unit ≫ g'.hom = M.unit⟩ := (M'.universal M.spectrum).2 M.unit
  refine ⟨⟨g, g', (M.universal M.spectrum).1 ?_, (M'.universal M'.spectrum).1 ?_⟩, hg⟩
  · change M.unit ≫ g.hom ≫ g'.hom = M.unit ≫ 𝟙 _
    rw [← Category.assoc, hg, hg', Category.comp_id]
  · change M'.unit ≫ g'.hom ≫ g.hom = M'.unit ≫ 𝟙 _
    rw [← Category.assoc, hg', hg, Category.comp_id]

end SphereUnitsMonoidFCP

namespace CategoryTheory.SimplicialObject

variable (G : SimplicialObject MonCat.{u})

/-- `BG` has exactly one vertex `∗`. -/
theorem delooping_zero_subsingleton : Subsingleton ((delooping G) _⦋0⦌) :=
  ⟨fun p q => by
    apply Subtype.ext; apply Prod.ext
    · funext i j
      have hji : j ≤ i :=
        le_of_eq (Fin.ext ((Nat.lt_one_iff.1 j.2).trans (Nat.lt_one_iff.1 i.2).symm))
      exact (p.2.1 i j hji).trans (q.2.1 i j hji).symm
    · exact funext fun _ => Subsingleton.elim _ _⟩

/-- The degenerate loop `s₀ ∗` at `∗` is the unit of the monoid `G₁` of 1-simplices of `G`. -/
theorem delooping_σ_pt : ((delooping G).σ 0 (deloopingPt G)).1.1 0 1 = (1 : G _⦋1⦌) :=
  map_one _

/-- Every vertex `x` of a quasi-category carries a `G`-action: the trivial one, sending each
`n`-simplex of `BG` to the degenerate `n`-simplex at `x`. -/
theorem DeloopingAction.nonempty (C : SSet.{u}) [C.Quasicategory] (x : C _⦋0⦌) :
    Nonempty (DeloopingAction G C x) :=
  ⟨⟨{ app n := TypeCat.ofHom fun _ => C.map (SimplexCategory.const n.unop ⦋0⦌ 0).op x
      naturality _ _ θ := by
        ext
        change _ = C.map θ (C.map _ x)
        rw [← Functor.map_comp_apply]
        exact congrArg (fun g => C.map g x)
          (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)).symm }, by
    change C.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x = x
    rw [show (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) from
      Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _), Functor.map_id]
    rfl⟩⟩

end CategoryTheory.SimplicialObject
