import Canon.AlgebraicTopology.ModelCategory.Equivariant.Family
import Canon.AlgebraicTopology.Spectrum.GammaSpace
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Compactification.OnePoint.Basic

universe w u

open CategoryTheory Limits Opposite MonoidalCategory FinBasedSet

noncomputable section

/-- The restriction `X^a → Y^b` of `φ` to fixed points, for `φ` intertwining `a i` and `b i`.
See more: Schwede, Global homotopy theory, Definition B.44.
Catalogue: ht-def-strict-equivalence-of-g-spaces. -/
def ContinuousMap.restrictFixed {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {ι : Type*} (a : ι → X → X) (b : ι → Y → Y) (φ : C(X, Y))
    (h : ∀ i x, φ (a i x) = b i (φ x)) :
    C({x // ∀ i, a i x = x}, {y // ∀ i, b i y = y}) :=
  ⟨fun x => ⟨φ x, fun i => (h i x).symm.trans (congrArg φ (x.2 i))⟩,
    (φ.continuous.comp continuous_subtype_val).subtype_mk _⟩

namespace FinBasedSet

/-- The finite based set `S₊ = Option S`, based at `none`; `plus n` is `plusOf (Fin n)`.
See more: Schwede, Global homotopy theory, p. 779, prose (immediately preceding Definition B.49).
Catalogue: ht-con-evaluation-map-p-s-for-a-space. -/
abbrev plusOf (S : Type) [Finite S] : FinBasedSet :=
  ⟨Pointed.of (none : Option S), (inferInstance : Finite (Option S))⟩

/-- `f₊ : S₊ → T₊` for a map `f : S → T` of finite sets.
See more: Schwede, Global homotopy theory, p. 779, prose (immediately preceding Definition B.49).
Catalogue: ht-con-evaluation-map-p-s-for-a-space. -/
def optionMap {S T : Type} [Finite S] [Finite T] (f : S → T) : plusOf S ⟶ plusOf T :=
  ObjectProperty.homMk ⟨Option.map f, rfl⟩

open scoped Classical in
/-- `p_s : S₊ → 1₊`, sending `s` to `1` and every other point to the basepoint.
See more: Schwede, Global homotopy theory, p. 779, prose (immediately preceding Definition B.49).
Catalogue: ht-con-evaluation-map-p-s-for-a-space. -/
def proj {S : Type} [Finite S] (s : S) : plusOf S ⟶ plus 1 :=
  ObjectProperty.homMk ⟨fun o => if o = some s then some 0 else none,
    by simp only [reduceCtorEq, if_false]⟩

/-- The projection `p₁ : (S ⊔ S)₊ → S₊` onto the first summand (the second goes to `∗`).
See more: Schwede, Global homotopy theory, Remark B.58.
Catalogue: ht-con-abelian-monoid-structure-on-0-f-s-h-for-a-finite-g-set-s. -/
def sumFst (S : Type) [Finite S] : plusOf (S ⊕ S) ⟶ plusOf S :=
  ObjectProperty.homMk ⟨fun o => o.bind (Sum.elim some fun _ => none), rfl⟩

/-- The projection `p₂ : (S ⊔ S)₊ → S₊` onto the second summand.
See more: Schwede, Global homotopy theory, Remark B.58.
Catalogue: ht-con-abelian-monoid-structure-on-0-f-s-h-for-a-finite-g-set-s. -/
def sumSnd (S : Type) [Finite S] : plusOf (S ⊕ S) ⟶ plusOf S :=
  ObjectProperty.homMk ⟨fun o => o.bind (Sum.elim (fun _ => none) some), rfl⟩

/-- The poset of proper subsets `U ⊊ {1, …, n}`.
See more: Schwede, Global homotopy theory, Construction B.30.
Catalogue: ht-con-latching-map-2. -/
abbrev ProperSubset (n : ℕ) : Type := {U : Set (Fin n) // U ≠ Set.univ}

/-- `σ · U = σ(U)`, written `σ⁻¹⁻¹(U)`.
See more: Schwede, Global homotopy theory, Construction B.30.
Catalogue: ht-con-latching-map-2. -/
def ProperSubset.perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (U : ProperSubset n) : ProperSubset n :=
  ⟨σ.symm ⁻¹' U.1, fun h => U.2 (Set.eq_univ_of_forall fun x => by
    simpa only [Set.mem_preimage, Equiv.symm_apply_apply] using
      Set.eq_univ_iff_forall.1 h (σ x))⟩

/-- The diagram `U ↦ U₊` on proper subsets.
See more: Schwede, Global homotopy theory, Construction B.30.
Catalogue: ht-con-latching-map-2. -/
def properSubsetDiagram (n : ℕ) : ProperSubset n ⥤ FinBasedSet where
  obj U := plusOf U.1
  map f := optionMap (Set.inclusion f.le)
  map_id _ := InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => by cases o <;> rfl))
  map_comp _ _ := InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => by cases o <;> rfl))

end FinBasedSet

namespace FinBasedSet

/-- `(σ|_U)₊ : U₊ → σ(U)₊`, by which `σ ∈ Σₙ` acts on the latching object.
See more: Schwede, Global homotopy theory, Construction B.30.
Catalogue: ht-con-latching-map-2. -/
def ProperSubset.permMap {n : ℕ} (σ : Equiv.Perm (Fin n)) (U : ProperSubset n) :
    plusOf U.1 ⟶ plusOf (U.perm σ).1 :=
  optionMap fun u => ⟨σ u, show σ.symm (σ u) ∈ U.1 from (σ.symm_apply_apply u.1).symm ▸ u.2⟩

section Latching

variable {C : Type*} [Category C] (F : FinBasedSet ⥤ C) (n : ℕ)
  [HasColimitsOfShape (ProperSubset n) C]

/-- The latching object `colim_{U ⊊ {1,…,n}} F(U₊)`.
See more: Schwede, Global homotopy theory, Construction B.30.
Catalogue: ht-con-latching-map-2. -/
def latchingObject : C := colimit (properSubsetDiagram n ⋙ F)

/-- The latching map `l_n : colim_{U ⊊ {1,…,n}} F(U₊) → F(n₊)`, induced by the inclusions.
See more: Schwede, Global homotopy theory, Construction B.30.
Catalogue: ht-con-latching-map-2. -/
def latchingMap : latchingObject F n ⟶ F.obj (plus n) :=
  colimit.desc (properSubsetDiagram n ⋙ F) (Cocone.mk (F.obj (plus n)) (NatTrans.mk
    (fun U => F.map (optionMap (Subtype.val : U.1 → Fin n))) fun U V f =>
      (F.map_comp _ _).symm.trans ((congrArg F.map (show (properSubsetDiagram n).map f ≫
        optionMap (Subtype.val : V.1 → Fin n) = optionMap (Subtype.val : U.1 → Fin n) from
        InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => by cases o <;> rfl)))).trans
        (Category.comp_id _).symm)))

end Latching

end FinBasedSet

/-- A map `p` of `Σₙ`-objects of `G`-spaces with continuous `G`-action whose `K`-fixed points, for
every closed `K ≤ G × Σₙ`, have the right lifting property against all `∂Dᵏ → Dᵏ`.
See more: Schwede, Global homotopy theory, Definition B.33.
Catalogue: ht-def-g-cofibrant-gamma-space. -/
def Action.IsEquivAcyclicFibration {G : Type w} [Group G] [TopologicalSpace G] {n : ℕ}
    {X Y : Action (Action TopCat.{u} G) (Equiv.Perm (Fin n))} (p : X ⟶ Y) : Prop :=
  (Continuous fun q : G × X.V.V => TopCat.Hom.hom (X.V.ρ q.1) q.2) ∧
  (Continuous fun q : G × Y.V.V => TopCat.Hom.hom (Y.V.ρ q.1) q.2) ∧
  ∀ K : Subgroup (G × Equiv.Perm (Fin n)), (∀ σ, IsClosed {g | (g, σ) ∈ K}) →
    TopCat.diskBoundaryInclusions.rlp (TopCat.ofHom (ContinuousMap.restrictFixed
      (fun (k : K) x => TopCat.Hom.hom (X.V.ρ k.1.1) (TopCat.Hom.hom (X.ρ k.1.2).hom x))
      (fun (k : K) y => TopCat.Hom.hom (Y.V.ρ k.1.1) (TopCat.Hom.hom (Y.ρ k.1.2).hom y))
      p.hom.hom.hom fun k x => (congrArg (fun φ => TopCat.Hom.hom φ _) (p.hom.comm k.1.1)).trans
        (congrArg _ (congrArg (fun φ => TopCat.Hom.hom (Action.Hom.hom φ) x) (p.comm k.1.2)))))

variable {G : Type w} [Group G] [TopologicalSpace G]

/-- A Γ-G-space: a reduced functor `F : Γ → GT` to `G`-spaces (`F(0₊)` is one point).
See more: Schwede, Global homotopy theory, p. 765, prose.
Catalogue: ht-def-gamma-g-space-equivariant-segal-gamma-space. -/
abbrev GammaGSpace (G : Type w) [Group G] [TopologicalSpace G] : Type _ :=
  ObjectProperty.FullSubcategory fun F : FinBasedSet ⥤ ContAction TopCat.{u} G =>
    Nonempty (Unique (F.obj (plus 0)).obj.V)

/-- The `H`-fixed points `X^H` of a `G`-space, a `G/H`-space for `H` normal: `gH` acts by `g`, and
the action is continuous because `(G/H) × X^H` is a quotient of `G × X^H`.
See more: Schwede, Global homotopy theory, p. 768, prose.
Catalogue: ht-def-h-fixed-point-gamma-g-h-space-f-h. -/
def ContAction.fixedQuotient [IsTopologicalGroup G] (H : Subgroup G) [H.Normal] :
    ContAction TopCat.{u} G ⥤ ContAction TopCat.{u} (G ⧸ H) :=
  ObjectProperty.lift _
    { obj X :=
        { V := TopCat.of {x : (X.obj.V : Type u) // ∀ h : H, TopCat.Hom.hom (X.obj.ρ h) x = x}
          ρ := QuotientGroup.lift H
            { toFun g := TopCat.ofHom ⟨fun x => ⟨TopCat.Hom.hom (X.obj.ρ g) x.1, fun h => by
                have m := fun a b y =>
                  congrArg (fun φ => TopCat.Hom.hom φ y) (X.obj.ρ.map_mul a b)
                have hm : g⁻¹ * (h : G) * g ∈ H := by
                  simpa only [inv_inv] using (inferInstance : H.Normal).conj_mem _ h.2 g⁻¹
                refine (m _ _ _).symm.trans ((congrArg
                  (fun a => TopCat.Hom.hom (X.obj.ρ a) x.1)
                  (show (h : G) * g = g * (g⁻¹ * h * g) by group)).trans ((m _ _ _).trans ?_))
                exact congrArg _ (x.2 ⟨_, hm⟩)⟩,
                ((TopCat.Hom.hom (X.obj.ρ g)).continuous.comp
                  continuous_subtype_val).subtype_mk _⟩
              map_one' := TopCat.ext fun x => Subtype.ext
                (congrArg (fun φ => TopCat.Hom.hom φ x.1) X.obj.ρ.map_one)
              map_mul' a b := TopCat.ext fun x => Subtype.ext (congrArg
                (fun φ => TopCat.Hom.hom φ x.1) (X.obj.ρ.map_mul a b)) }
            fun h hh => TopCat.ext fun x => Subtype.ext (x.2 ⟨h, hh⟩) }
      map f :=
        { hom := TopCat.ofHom ⟨fun x => ⟨f.hom.hom.hom x.1, fun h => (congrArg
            (fun φ => TopCat.Hom.hom φ x.1) (f.hom.comm h)).symm.trans (congrArg _ (x.2 h))⟩,
            (f.hom.hom.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩
          comm q := QuotientGroup.induction_on q fun g => TopCat.ext fun x => Subtype.ext
            (congrArg (fun φ => TopCat.Hom.hom φ x.1) (f.hom.comm g)) }
      map_id _ := rfl
      map_comp _ _ := rfl }
    fun X => (Action.isContinuous_def _).2 <| by
      refine (QuotientGroup.isOpenQuotientMap_mk.prodMap
        IsOpenQuotientMap.id).isQuotientMap.continuous_iff.2 ?_
      exact (((Action.isContinuous_def _).1 X.property).comp (continuous_fst.prodMk
        ((continuous_subtype_val (p := fun x : (X.obj.V : Type u) =>
          ∀ h : H, TopCat.Hom.hom (X.obj.ρ h) x = x)).comp continuous_snd))).subtype_mk _

namespace GammaGSpace

/-- The underlying Γ-space of a Γ-G-space.
See more: Schwede, Global homotopy theory, p. 765, prose.
Catalogue: ht-def-gamma-g-space-equivariant-segal-gamma-space. -/
def toGammaSpace (F : GammaGSpace.{w, u} G) : GammaSpace.{u} :=
  ⟨F.obj ⋙ ObjectProperty.ι _ ⋙ Action.forget TopCat G, F.property⟩

/-- `g ∈ G` acting on `F(A)`.
See more: Schwede, Global homotopy theory, p. 765, prose.
Catalogue: ht-def-gamma-g-space-equivariant-segal-gamma-space. -/
abbrev act (F : GammaGSpace.{w, u} G) (A : FinBasedSet) (g : G) :
    C((F.obj.obj A).obj.V, (F.obj.obj A).obj.V) :=
  TopCat.Hom.hom ((F.obj.obj A).obj.ρ g)

/-- `F(f) : F(A) → F(B)` on underlying spaces.
See more: Schwede, Global homotopy theory, p. 765, prose.
Catalogue: ht-def-gamma-g-space-equivariant-segal-gamma-space. -/
abbrev mapFun (F : GammaGSpace.{w, u} G) {A B : FinBasedSet} (f : A ⟶ B) :
    C((F.obj.obj A).obj.V, (F.obj.obj B).obj.V) :=
  (F.obj.map f).hom.hom.hom

/-- The fixed-point Γ-G/H-space `F^H = (-)^H ∘ F`, `H` a normal subgroup: the unique point of
`F(0₊)` is `H`-fixed, so `F^H` is reduced.
See more: Schwede, Global homotopy theory, p. 768, prose.
Catalogue: ht-def-h-fixed-point-gamma-g-h-space-f-h. -/
def fixedPoints [IsTopologicalGroup G] (F : GammaGSpace.{w, u} G) (H : Subgroup G) [H.Normal] :
    GammaGSpace.{w, u} (G ⧸ H) :=
  ⟨F.obj ⋙ ContAction.fixedQuotient H, F.property.map fun u =>
    { default := ⟨u.default, fun _ => u.uniq _⟩
      uniq := fun x => Subtype.ext (u.uniq x.1) }⟩

/-- The diagonal action `k · x = k · F(α(k)₊)(x)` of `K ≤ G` on `F(S₊)`, through `α : K → Σ_S`.
See more: Schwede, Global homotopy theory, Definition B.44.
See more: Schwede, Global homotopy theory, Definition B.49.
Catalogue: ht-def-strict-equivalence-of-g-spaces. -/
def graphAct (F : GammaGSpace.{w, u} G) {S : Type} [Finite S] {K : Subgroup G}
    (α : K →* Equiv.Perm S) (k : K) (x : (F.obj.obj (plusOf S)).obj.V) :
    (F.obj.obj (plusOf S)).obj.V :=
  F.act _ k (F.mapFun (optionMap (α k)) x)

/-- The fixed points `F(S₊)^α` of the diagonal action through `α`.
See more: Schwede, Global homotopy theory, Definition B.44.
Catalogue: ht-def-strict-equivalence-of-g-spaces. -/
abbrev GraphFixed (F : GammaGSpace.{w, u} G) {S : Type} [Finite S] {K : Subgroup G}
    (α : K →* Equiv.Perm S) : Type u :=
  {x // ∀ k, F.graphAct α k x = x}

/-- `ψ : E → F` is a strict equivalence: for `n ≥ 1`, `ψ(n₊)` is an `F(G; Σₙ)`-equivalence, i.e.
a weak equivalence on the fixed points of every graph `{(k, α(k))}`, `K` closed, `α` continuous.
See more: Schwede, Global homotopy theory, Definition B.44.
Catalogue: ht-def-strict-equivalence-of-g-spaces. -/
def IsStrictEquivalence {E F : GammaGSpace.{w, u} G} (ψ : E ⟶ F) : Prop :=
  ∀ n ≥ 1, ∀ K : Subgroup G, IsClosed (K : Set G) → ∀ α : K →* Equiv.Perm (Fin n),
    IsOpen (α.ker : Set K) → SSet.IsWeakEquivalence (TopCat.toSSet.map (TopCat.ofHom
      (ContinuousMap.restrictFixed (E.graphAct α) (F.graphAct α) (ψ.hom.app _).hom.hom.hom
        fun k x => (congrArg (fun φ => TopCat.Hom.hom φ _) ((ψ.hom.app _).hom.comm k)).trans
          (congrArg (F.act _ k) (congrArg (fun φ => φ.hom.hom.hom x)
            (ψ.hom.naturality (optionMap (α k))))))))

end GammaGSpace

/-- The evaluation map `P_S : X(S₊) → map(S, X(1₊))`, `P_S(x)(s) = X(p_s)(x)`.
See more: Schwede, Global homotopy theory, p. 779, prose (immediately preceding Definition B.49).
Catalogue: ht-con-evaluation-map-p-s-for-a-space. -/
def GammaSpace.evalMap (X : GammaSpace.{u}) (S : Type) [Finite S] :
    X.obj.obj (plusOf S) ⟶ TopCat.of (S → X.obj.obj (plus 1)) :=
  TopCat.ofHom ⟨fun x s => X.obj.map (proj s) x,
    continuous_pi fun s => (X.obj.map (proj s)).hom.continuous⟩

namespace GammaGSpace

open scoped Classical in
/-- `F` is special: for closed `H ≤ G` and finite `H`-sets `S` with open stabilisers,
`(P_S)^H : F(S₊)^H → map_H(S, F(1₊))` is a weak equivalence.
See more: Schwede, Global homotopy theory, Definition B.49.
Catalogue: ht-def-special-space-2. -/
def IsSpecial (F : GammaGSpace.{w, u} G) : Prop :=
  ∀ H : Subgroup G, IsClosed (H : Set G) → ∀ (S : Type) [Finite S] [MulAction H S],
    IsOpen ((MulAction.toPermHom H S).ker : Set H) →
    SSet.IsWeakEquivalence (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.restrictFixed
      (F.graphAct (MulAction.toPermHom H S))
      (fun h (f : S → (F.obj.obj (plus 1)).obj.V) s =>
        F.act _ h (f ((MulAction.toPermHom H S h).symm s)))
      (F.toGammaSpace.evalMap S).hom fun h x => funext fun s =>
        (congrArg (fun φ => TopCat.Hom.hom φ (F.mapFun (optionMap (MulAction.toPermHom H S h)) x))
          ((F.obj.map (proj s)).hom.comm h)).trans (congrArg (F.act _ h)
          ((congrArg (fun φ => φ.hom.hom.hom x) (F.obj.map_comp
            (optionMap (MulAction.toPermHom H S h)) (proj s))).symm.trans
            (congrArg (fun f => F.mapFun f x) (show
              optionMap (MulAction.toPermHom H S h) ≫ proj s =
                proj ((MulAction.toPermHom H S h).symm s) from InducedCategory.hom_ext
              (Pointed.Hom.ext (funext fun o => by
                cases o with
                | none => rfl
                | some t => exact if_congr (Option.some_inj.trans
                    ((Equiv.eq_symm_apply _).symm.trans Option.some_inj.symm)) rfl rfl)))))))))

/-- `π₀(F(f)^K)` for `f : S₊ → T₊` intertwining `α` and `β`.
See more: Schwede, Global homotopy theory, Remark B.58.
Catalogue: ht-con-abelian-monoid-structure-on-0-f-s-h-for-a-finite-g-set-s. -/
def fixedπ₀Map (F : GammaGSpace.{w, u} G) {S T : Type} [Finite S] [Finite T] {K : Subgroup G}
    (α : K →* Equiv.Perm S) (β : K →* Equiv.Perm T) (f : plusOf S ⟶ plusOf T)
    (hf : ∀ k, optionMap (α k) ≫ f = f ≫ optionMap (β k)) :
    ZerothHomotopy (F.GraphFixed α) → ZerothHomotopy (F.GraphFixed β) :=
  let φ := ContinuousMap.restrictFixed (F.graphAct α) (F.graphAct β) (F.mapFun f) fun k x =>
    (congrArg (fun ψ => TopCat.Hom.hom ψ _) ((F.obj.map f).hom.comm k)).trans (congrArg (F.act _ k)
      ((congrArg (fun ψ => ψ.hom.hom.hom x) (F.obj.map_comp (optionMap (α k)) f)).symm.trans
        ((congrArg (fun g => F.mapFun g x) (hf k)).trans
          (congrArg (fun ψ => ψ.hom.hom.hom x) (F.obj.map_comp f (optionMap (β k)))))))
  Quotient.map' φ fun _ _ h => h.map φ.continuous

/-- The restriction `π₀(F(S₊)^H) → π₀(F(S₊)^K)` for `K ≤ H`, induced by the inclusion of fixed
points.
See more: Schwede, Global homotopy theory, Remark B.58.
Catalogue: ht-con-abelian-monoid-structure-on-0-f-s-h-for-a-finite-g-set-s. -/
def fixedπ₀Restrict (F : GammaGSpace.{w, u} G) {S : Type} [Finite S] {K H : Subgroup G}
    (hKH : K ≤ H) (α : H →* Equiv.Perm S) :
    ZerothHomotopy (F.GraphFixed α) →
      ZerothHomotopy (F.GraphFixed (α.comp (Subgroup.inclusion hKH))) :=
  let φ : C(F.GraphFixed α, F.GraphFixed (α.comp (Subgroup.inclusion hKH))) :=
    ⟨fun x => ⟨x.1, fun k => x.2 (Subgroup.inclusion hKH k)⟩,
      continuous_subtype_val.subtype_mk _⟩
  Quotient.map' φ fun _ _ h => h.map φ.continuous

open scoped Classical in
/-- The sum on `π₀(F(S₊)^K)`: `π₀(∇) ∘ (π₀(p₁), π₀(p₂))⁻¹`, `K` acting on `S` through `α` (for a
finite `G`-set `S` and `K = H`: `α = (G → Σ_S)|_H`).
See more: Schwede, Global homotopy theory, Remark B.58.
Catalogue: ht-con-abelian-monoid-structure-on-0-f-s-h-for-a-finite-g-set-s. -/
def fixedAdd (F : GammaGSpace.{w, u} G) {S : Type} [Finite S] {K : Subgroup G}
    (α : K →* Equiv.Perm S) (a b : ZerothHomotopy (F.GraphFixed α)) :
    ZerothHomotopy (F.GraphFixed α) :=
  let α₂ : K →* Equiv.Perm (S ⊕ S) := (Equiv.Perm.sumCongrHom S S).comp (α.prod α)
  have h (f : plusOf (S ⊕ S) ⟶ plusOf S) (hf : ∀ k o, (optionMap (α₂ k) ≫ f).hom.toFun o =
      (f ≫ optionMap (α k)).hom.toFun o) : ∀ k, optionMap (α₂ k) ≫ f = f ≫ optionMap (α k) :=
    fun k => InducedCategory.hom_ext (Pointed.Hom.ext (funext (hf k)))
  have h₁ := h (sumFst S) fun _ o => by rcases o with _ | _ | _ <;> rfl
  have h₂ := h (sumSnd S) fun _ o => by rcases o with _ | _ | _ <;> rfl
  have h₃ := h (optionMap (Sum.elim id id)) fun _ o => by rcases o with _ | _ | _ <;> rfl
  if e : ∃ x, F.fixedπ₀Map α₂ α (sumFst S) h₁ x = a ∧ F.fixedπ₀Map α₂ α (sumSnd S) h₂ x = b
  then F.fixedπ₀Map α₂ α (optionMap (Sum.elim id id)) h₃ e.choose
  else a

/-- The sum on `π₀(F(1₊)^H)`: `π₀(F(∇)^H) ∘ (π₀(F(p₁)^H), π₀(F(p₂)^H))⁻¹`.
See more: Schwede, Global homotopy theory, p. 786, prose (immediately preceding Definition B.57).
Catalogue: ht-con-abelian-monoid-structure-on-0-f-1-h-for-a-special-g-space. -/
def addOne (F : GammaGSpace.{w, u} G) (H : Subgroup G) :
    ZerothHomotopy (F.GraphFixed (1 : H →* Equiv.Perm (Fin 1))) →
      ZerothHomotopy (F.GraphFixed (1 : H →* Equiv.Perm (Fin 1))) →
      ZerothHomotopy (F.GraphFixed (1 : H →* Equiv.Perm (Fin 1))) :=
  F.fixedAdd 1

/-- `F` is very special: special, and every `π₀(F(1₊)^H)` (closed `H`) is a group: every `a + -`
is onto.
See more: Schwede, Global homotopy theory, Definition B.57.
Catalogue: ht-def-very-special-space-2. -/
def IsVerySpecial (F : GammaGSpace.{w, u} G) : Prop :=
  F.IsSpecial ∧ ∀ H : Subgroup G, IsClosed (H : Set G) → ∀ a c, ∃ b, F.addOne H a b = c

/-- `F` is G-cofibrant: for `n ≥ 1`, the latching map `l_n` is a `(G × Σₙ)`-cofibration.
See more: Schwede, Global homotopy theory, Definition B.33.
Catalogue: ht-def-g-cofibrant-gamma-space. -/
def IsGCofibrant (F : GammaGSpace.{w, u} G) : Prop :=
  ∀ n ≥ 1, ∀ ⦃X Y : Action (Action TopCat.{u} G) (Equiv.Perm (Fin n))⦄ (p : X ⟶ Y),
    Action.IsEquivAcyclicFibration p →
    ∀ (a : latchingObject (F.obj ⋙ ObjectProperty.ι _) n ⟶ X.V)
      (b : (F.obj.obj (plus n)).obj ⟶ Y.V),
      (∀ (σ : Equiv.Perm (Fin n)) (U : ProperSubset n), colimit.ι _ U ≫ a ≫ X.ρ σ =
        (F.obj.map (ProperSubset.permMap σ U)).hom ≫
          colimit.ι (properSubsetDiagram n ⋙ F.obj ⋙ ObjectProperty.ι _) (U.perm σ) ≫ a) →
      (∀ σ : Equiv.Perm (Fin n), (F.obj.map (optionMap σ)).hom ≫ b = b ≫ Y.ρ σ) →
      a ≫ p.hom = latchingMap (F.obj ⋙ ObjectProperty.ι _) n ≫ b →
      ∃ c : (F.obj.obj (plus n)).obj ⟶ X.V,
        (∀ σ : Equiv.Perm (Fin n), (F.obj.map (optionMap σ)).hom ≫ c = c ≫ X.ρ σ) ∧
        latchingMap (F.obj ⋙ ObjectProperty.ι _) n ≫ c = a ∧ c ≫ p.hom = b

/-- The action of `g ∈ G` as an endomorphism of the underlying Γ-space.
See more: Schwede, Global homotopy theory, p. 773, prose.
Catalogue: ht-con-orthogonal-g-spectrum-associated-to-a-gamma-g-space. -/
def actHom (F : GammaGSpace.{w, u} G) (g : G) : F.toGammaSpace ⟶ F.toGammaSpace :=
  ObjectProperty.homMk
    { app A := TopCat.ofHom (F.act A g)
      naturality _ _ f := TopCat.ext fun x =>
        (congrArg (fun φ => TopCat.Hom.hom φ x) ((F.obj.map f).hom.comm g)).symm }

end GammaGSpace

namespace PointedTopCat

/-- The smash product `K ∧ L = (K × L)/(K × {∗} ∪ {∗} × L)` of based spaces (product topology).
See more: Schwede, Global homotopy theory, p. 763, unnumbered.
Catalogue: ht-con-assembly-map-for-the-prolongation-of-a-k-space. -/
def smash (K L : PointedTopCat.{u}) : PointedTopCat.{u} :=
  PointedTopCat.of (Quot fun p q : K.right × L.right =>
    (p.1 = K.pt ∨ p.2 = L.pt) ∧ (q.1 = K.pt ∨ q.2 = L.pt)) (Quot.mk _ (K.pt, L.pt))

/-- `L ↦ K ∧ L`, functorial in `L`.
See more: Schwede, Global homotopy theory, p. 763, unnumbered.
Catalogue: ht-con-shifted-space-f-k. -/
def smashRight (K : PointedTopCat.{u}) : PointedTopCat.{u} ⥤ PointedTopCat.{u} where
  obj L := smash K L
  map {L L'} f :=
    have hf : f.right.hom L.pt = L'.pt :=
      congrArg (fun φ => TopCat.Hom.hom φ PUnit.unit) (Under.w f)
    Under.homMk (TopCat.ofHom ⟨Quot.lift (fun p => Quot.mk _ (p.1, f.right.hom p.2)) fun _ _ h =>
        Quot.sound ⟨h.1.imp_right fun e => (congrArg f.right.hom e).trans hf,
          h.2.imp_right fun e => (congrArg f.right.hom e).trans hf⟩,
      continuous_quot_lift _ (continuous_quot_mk.comp
        (continuous_fst.prodMk (f.right.hom.continuous.comp continuous_snd)))⟩)
      (TopCat.ext fun _ => Quot.sound ⟨Or.inl rfl, Or.inl rfl⟩)
  map_id _ := Under.UnderMorphism.ext (TopCat.ext fun x => Quot.inductionOn x fun _ => rfl)
  map_comp _ _ := Under.UnderMorphism.ext (TopCat.ext fun x => Quot.inductionOn x fun _ => rfl)

/-- `k ∧ - : L → K ∧ L` for `k ∈ K`.
See more: Schwede, Global homotopy theory, p. 763, unnumbered.
Catalogue: ht-con-assembly-map-for-the-prolongation-of-a-k-space. -/
def smashPoint {K : PointedTopCat.{u}} (k : K.right) (L : PointedTopCat.{u}) :
    L ⟶ (smashRight K).obj L :=
  Under.homMk (TopCat.ofHom ⟨fun l => Quot.mk _ (k, l),
    continuous_quot_mk.comp (continuous_const.prodMk continuous_id)⟩)
    (TopCat.ext fun _ => Quot.sound ⟨Or.inr rfl, Or.inl rfl⟩)

/-- The representation sphere `S^V = V ∪ {∞}`, based at `∞`.
See more: Schwede, Global homotopy theory, p. 773, prose.
Catalogue: ht-con-orthogonal-g-spectrum-associated-to-a-gamma-g-space. -/
def representationSphere (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : PointedTopCat.{u} :=
  PointedTopCat.of (OnePoint V) OnePoint.infty

end PointedTopCat

/-- A finite based set as a discrete based space.
See more: Schwede, Global homotopy theory, p. 763, unnumbered.
Catalogue: ht-con-shifted-space-f-k. -/
def FinBasedSet.toPointedTop : FinBasedSet ⥤ PointedTopCat.{u} where
  obj A := Under.mk (Y := TopCat.discrete.obj (ULift.{u} A.obj.X))
    (TopCat.ofHom (Y := TopCat.discrete.obj (ULift.{u} A.obj.X))
      (ContinuousMap.const _ ⟨A.obj.point⟩))
  map f := Under.homMk (TopCat.discrete.map (↾fun x : ULift _ => (⟨f.hom.toFun x.down⟩ : ULift _)))
    (TopCat.ext fun _ => congrArg ULift.up f.hom.map_point)
  map_id _ := rfl
  map_comp _ _ := rfl
