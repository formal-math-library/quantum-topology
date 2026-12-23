import Canon.AlgebraicTopology.SimplicialSet.Pointed
import Canon.AlgebraicTopology.Spectrum.Symmetric.Ring
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.CategoryTheory.Comma.Arrow

universe u v w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

/-- The pair `(X, ∗)` of a based object `∗ = T → X`, as the arrow of its basepoint.
See more: May, A concise course in algebraic topology, §19.1, unnumbered.
Catalogue: ht-def-reduced-cohomology-3. -/
def CategoryTheory.Under.toArrow {C : Type u} [Category.{v} C] (T : C) : Under T ⥤ Arrow C where
  obj X := Arrow.mk X.hom
  map f := Arrow.homMk (𝟙 T) f.right
    (by simp only [Arrow.mk_left, Arrow.mk_right, Arrow.mk_hom, Category.id_comp, Under.w])

namespace AlgebraicTopology

/-- The reduced cohomology `Ẽ^q(X) = E^q(X, ∗)` of based objects `∗ → X` for a functor `E^q` on
pairs `(X, A)`, read as arrows `A → X`: the restriction of `E^q` along `X ↦ (X, ∗)`.
See more: May, A concise course in algebraic topology, §19.1, unnumbered.
Catalogue: ht-def-reduced-cohomology-3. -/
def reducedCohomology {C : Type u} [Category.{v} C] (T : C) {D : Type w} [Category D]
    (E : (Arrow C)ᵒᵖ ⥤ D) : (Under T)ᵒᵖ ⥤ D :=
  (Under.toArrow T).op ⋙ E

/-- A cohomology operation of type `q` and degree `n` between theories `Ẽ*`, `F̃*` (graded functors
to abelian groups on based objects of `C`): a natural transformation `Ẽ^q ⟶ F̃^(q+n)` of the
underlying set-valued functors, not required to be additive.
See more: May, A concise course in algebraic topology, §5, unnumbered Definition (p. 184).
Catalogue: ht-def-cohomology-operation-2. -/
abbrev CohomologyOperation {C : Type u} [Category.{v} C] (E F : ℤ → Cᵒᵖ ⥤ AddCommGrpCat.{w})
    (q n : ℤ) : Type _ :=
  E q ⋙ forget AddCommGrpCat ⟶ F (q + n) ⋙ forget AddCommGrpCat

end AlgebraicTopology

/-- The based simplicial set `X ∧ S¹`, `S¹ = Δ[1]/∂Δ[1]`.
See more: Schwede, Symmetric spectra, Definition 10.5.
Catalogue: ht-def-stable-cohomology-operation-3. -/
def PointedSSet.smashCircle (X : PointedSSet.{u}) : PointedSSet.{u} :=
  Under.mk (SSet.smashCubeBase X.right X.hom 1)

namespace SSet

/-- The simplicial set `Map((L, K), (Y, ∗))` for `f : K → L` and pointed `Y`; its
`n`-simplices are the maps `g : L × Δ[n] → Y` with `g ∘ (f × Δ[n]) = ∗`. For `f` the basepoint
`∗ → X` of a based `X` it is `PointedSSet.mappingSpaceObj X Y`, by the same formula.
See more: Schwede, Symmetric spectra, Definition 10.5.
Catalogue: ht-def-stable-cohomology-operation-3. -/
def relMappingSpace (f : Arrow SSet.{u}) (Y : PointedSSet.{u}) : SSet.{u} :=
  ((⟨fun n => {g | f.hom ▷ SSet.stdSimplex.obj n.unop ≫ g = toUnit _ ≫ Y.hom}, fun θ g hg => by
      change f.hom ▷ _ ≫ (f.right ◁ SSet.stdSimplex.map θ.unop ≫ g) = toUnit _ ≫ Y.hom
      rw [← whisker_exchange_assoc, hg, ← Category.assoc,
        toUnit_unique (_ ≫ toUnit _) (toUnit _)]⟩ :
    Subcomplex ((SSet.stdSimplex ⋙ tensorLeft f.right).op ⋙ yoneda.obj Y.right)) : SSet.{u})

/-- `g ↦ (φ.right × Δ[n]) ≫ g ≫ h` for a map of pairs `φ` and a pointed map `h`.
See more: Schwede, Symmetric spectra, Definition 10.5.
Catalogue: ht-def-stable-cohomology-operation-3. -/
def relMappingSpaceMap {f f' : Arrow SSet.{u}} (φ : f ⟶ f') {Y Y' : PointedSSet.{u}}
    (h : Y ⟶ Y') : relMappingSpace f' Y ⟶ relMappingSpace f Y' where
  app _ := TypeCat.ofHom fun g => ⟨φ.right ▷ _ ≫ g.1 ≫ h.right, by
    have hg : f'.hom ▷ _ ≫ g.1 = toUnit _ ≫ Y.hom := g.2
    change f.hom ▷ _ ≫ φ.right ▷ _ ≫ g.1 ≫ h.right = toUnit _ ≫ Y'.hom
    rw [← comp_whiskerRight_assoc, ← Arrow.w φ, comp_whiskerRight_assoc, reassoc_of% hg, Under.w h,
      ← Category.assoc, toUnit_unique (_ ≫ toUnit _) (toUnit _)]⟩
  naturality _ _ θ := by
    ext g
    refine Subtype.ext ?_
    change φ.right ▷ _ ≫ (f'.right ◁ _ ≫ g.1) ≫ h.right = f.right ◁ _ ≫ φ.right ▷ _ ≫ g.1 ≫ h.right
    rw [whisker_exchange_assoc, Category.assoc]

/-- `(L, K) ↦ Map((L, K), (Y, ∗))`, contravariant in the pair.
See more: Schwede, Symmetric spectra, Definition 10.5.
Catalogue: ht-def-stable-cohomology-operation-3. -/
def relMappingSpaceFunctor (Y : PointedSSet.{u}) : (Arrow SSet.{u})ᵒᵖ ⥤ SSet.{u} where
  obj f := relMappingSpace f.unop Y
  map φ := relMappingSpaceMap φ.unop (𝟙 Y)
  map_id _ := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
    Subtype.ext (by
      change _ ▷ _ ≫ _ ≫ _ = _
      simp only [unop_id, Arrow.id_right, id_whiskerRight, Functor.comp_obj, Functor.op_obj,
        yoneda_obj_obj, Set.mem_ofPred_eq, Under.id_right, Category.comp_id, Category.id_comp,
        NatTrans.id_app, id_apply]))
  map_comp _ _ := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
    Subtype.ext (by
      change _ ▷ _ ≫ _ ≫ _ = _ ▷ _ ≫ (_ ▷ _ ≫ _ ≫ _) ≫ _
      simp only [unop_comp, Arrow.comp_right, comp_whiskerRight, Functor.comp_obj, Functor.op_obj,
        yoneda_obj_obj, Set.mem_ofPred_eq, Under.id_right, Category.comp_id, Category.assoc]))

/-- Postcomposition with a pointed map `h : Y → Y'`, natural in the pair.
See more: Schwede, Symmetric spectra, §10, unnumbered (between Definition 10.5 and Theorem 10.6).
Catalogue: ht-con-evaluation-map-from-graded-morphisms-of-eilenberg-maclane-sp. -/
def relMappingSpacePost {Y Y' : PointedSSet.{u}} (h : Y ⟶ Y') :
    relMappingSpaceFunctor Y ⟶ relMappingSpaceFunctor Y' where
  app f := relMappingSpaceMap (𝟙 f.unop) h
  naturality _ _ _ := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
    Subtype.ext (by
      change _ ▷ _ ≫ (_ ▷ _ ≫ _ ≫ _) ≫ _ = _ ▷ _ ≫ (_ ▷ _ ≫ _ ≫ _) ≫ _
      simp only [Arrow.id_right, id_whiskerRight, Functor.comp_obj, Functor.op_obj,
        yoneda_obj_obj, Set.mem_ofPred_eq, Under.id_right, Category.comp_id, Category.assoc,
        Category.id_comp]))

/-- `Hⁿ(L, K; A) = π₀ Map((L, K), (A[Sⁿ], ∗))`, `A[Sⁿ]` level `n` of `HA`.
See more: Schwede, Symmetric spectra, Definition 10.5.
Catalogue: ht-def-stable-cohomology-operation-3. -/
noncomputable def relativeCohomology (A : Type u) [AddCommGroup A] (n : ℕ) :
    (Arrow SSet.{u})ᵒᵖ ⥤ Type u :=
  relMappingSpaceFunctor (Under.mk ((SSet.SymmetricSpectrum.eilenbergMacLane A).base n)) ⋙
    π₀Functor

namespace SymmetricSpectrum

variable (E : SSet.SymmetricSpectrum.{u})

/-- Level `n` of a spectrum as a pointed simplicial set.
See more: Schwede, Symmetric spectra, Definition 10.5.
Catalogue: ht-def-stable-cohomology-operation-3. -/
abbrev pointedLevel (n : ℕ) : PointedSSet.{u} := Under.mk (E.base n)

/-- For pointed `g : X × K → Eₙ`, the map `(X ∧ S¹) × K → Eₙ₊₁`,
`((x, t), s) ↦ σ(g(x, s), t)`.
See more: Schwede, Symmetric spectra, Definition 10.5.
Catalogue: ht-def-stable-cohomology-operation-3. -/
def suspensionMap (n : ℕ) (X : PointedSSet.{u}) {K : SSet.{u}} (g : X.right ⊗ K ⟶ E.X n)
    (hg : X.hom ▷ K ≫ g = toUnit _ ≫ E.base n) : smashCube X.right X.hom 1 ⊗ K ⟶ E.X (n + 1) where
  app m := TypeCat.ofHom fun ps => Quotient.lift
    (fun p => (E.σ n).app m ⟨g.app m ⟨p.1, ps.2⟩, p.2 0⟩) (by
      have hb : ∀ p ∈ smashCubeBad X.right X.hom 1 m,
          (E.σ n).app m ⟨g.app m ⟨p.1, ps.2⟩, p.2 0⟩ = (E.base (n + 1)).app m PUnit.unit := by
        rintro ⟨x, t⟩ (hx | ⟨i, hi⟩)
        · change x = X.hom.app m PUnit.unit at hx
          subst hx
          exact (congrArg (fun y => (E.σ n).app m ⟨y, t 0⟩)
            (ConcreteCategory.congr_hom (NatTrans.congr_app hg m) ⟨PUnit.unit, ps.2⟩)).trans
              (ConcreteCategory.congr_hom (NatTrans.congr_app (E.σ_base n) m) ⟨PUnit.unit, t 0⟩)
        · obtain rfl : i = 0 := Subsingleton.elim _ _
          exact ConcreteCategory.congr_hom (NatTrans.congr_app (E.σ_boundary n) m)
            ⟨g.app m ⟨x, ps.2⟩, ⟨t 0, hi⟩⟩
      rintro p q (rfl | ⟨hp, hq⟩)
      · rfl
      · exact (hb p hp).trans (hb q hq).symm) ps.1
  naturality m m' θ := ConcreteCategory.hom_ext _ _ fun ⟨x, s⟩ => by
    induction x using Quotient.ind with | _ p => ?_
    exact (congrArg (fun y => (E.σ n).app m' ⟨y, (Δ[1] : SSet.{u}).map θ (p.2 0)⟩)
      (NatTrans.naturality_apply g θ ⟨p.1, s⟩)).trans
        (NatTrans.naturality_apply (E.σ n) θ ⟨g.app m ⟨p.1, s⟩, p.2 0⟩)

/-- `Map_∗(X, Eₙ) → Map_∗(X ∧ S¹, Eₙ₊₁)`, `g ↦ σ ∘ (g ∧ S¹)`.
See more: Schwede, Symmetric spectra, Definition 10.5.
Catalogue: ht-def-stable-cohomology-operation-3. -/
def circleSuspension (n : ℕ) (X : PointedSSet.{u}) :
    relMappingSpace (Arrow.mk X.hom) (E.pointedLevel n) ⟶
      relMappingSpace (Arrow.mk X.smashCircle.hom)
        (E.pointedLevel (n + 1)) where
  app _ := TypeCat.ofHom fun g => ⟨E.suspensionMap n X g.1 g.2, by
    have hg : X.hom ▷ _ ≫ g.1 = toUnit _ ≫ E.base n := g.2
    change smashCubeBase X.right X.hom 1 ▷ _ ≫ E.suspensionMap n X g.1 g.2 =
      toUnit _ ≫ E.base (n + 1)
    exact NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun ⟨⟨⟩, s⟩ =>
      show (E.σ n).app m ⟨g.1.app m ⟨X.hom.app m PUnit.unit, s⟩, SSet.stdSimplex.const 1 0 m⟩ =
        (E.base (n + 1)).app m PUnit.unit from
        (congrArg (fun y => (E.σ n).app m ⟨y, SSet.stdSimplex.const 1 0 m⟩)
        (ConcreteCategory.congr_hom (NatTrans.congr_app hg m) ⟨PUnit.unit, s⟩)).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app (E.σ_base n) m)
            ⟨PUnit.unit, SSet.stdSimplex.const 1 0 m⟩))⟩
  naturality _ _ _ := by
    ext g
    refine Subtype.ext (NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun xs => ?_))
    obtain ⟨x, s⟩ := xs
    induction x using Quotient.ind
    rfl

/-- A degree-`i` map `E → F`, pointed maps `Eₙ → F_{i+n}` commuting with the structure
maps (a map of underlying sequential spectra `E → shⁱ F`).
See more: Schwede, Symmetric spectra, §10, unnumbered (between Definition 10.5 and Theorem 10.6).
Catalogue: ht-con-evaluation-map-from-graded-morphisms-of-eilenberg-maclane-sp. -/
structure GradedHom (F : SSet.SymmetricSpectrum.{u}) (i : ℕ) where
  /-- The component `Eₙ → F_{i+n}`. -/
  app (n : ℕ) : E.X n ⟶ F.X (i + n)
  /-- The components are pointed. -/
  base (n : ℕ) : E.base n ≫ app n = F.base (i + n)
  /-- The components commute with the structure maps. -/
  σ (n : ℕ) : E.σ n ≫ app (n + 1) = (app n ▷ Δ[1]) ≫ F.σ (i + n)

end SymmetricSpectrum

/-- `π₀ X = X₀ / {d₀ e − d₁ e}` for a simplicial set `X` whose simplices form abelian
groups with additive simplicial operators (a simplicial abelian group).
See more: Schwede, Symmetric spectra, Definition 10.5.
Catalogue: ht-def-stable-cohomology-operation-3. -/
@[instance_reducible]
noncomputable def π₀.addCommGroup (X : SSet.{u}) [∀ m, AddCommGroup (X.obj m)]
    (hX : ∀ ⦃m m' : SimplexCategoryᵒᵖ⦄ (θ : m ⟶ m') (a b : X.obj m),
      X.map θ (a + b) = X.map θ a + X.map θ b) : AddCommGroup (π₀ X) :=
  let d (i : Fin 2) : X _⦋1⦌ →+ X _⦋0⦌ := AddMonoidHom.mk' (X.δ i) (hX _)
  let H : AddSubgroup (X _⦋0⦌) := (d 0 - d 1).range
  Equiv.addCommGroup
    { toFun := π₀.lift (fun x => (x : X _⦋0⦌ ⧸ H)) fun x₀ x₁ ε =>
        (QuotientAddGroup.eq).2 ⟨ε.edge, by
          change X.δ 0 ε.edge - X.δ 1 ε.edge = -x₀ + x₁
          rw [ε.src_eq, ε.tgt_eq, neg_add_eq_sub]⟩
      invFun := fun q => Quotient.liftOn' q π₀.mk fun a b h => by
        obtain ⟨ε, hε⟩ := QuotientAddGroup.leftRel_apply.mp h
        change X.δ 0 ε - X.δ 1 ε = -a + b at hε
        refine π₀.sound (Edge.mk (ε + X.σ 0 (a - X.δ 1 ε)) ?_ ?_)
        · change d 1 (ε + X.σ 0 (a - X.δ 1 ε)) = a
          rw [map_add]
          change X.δ 1 ε + X.δ (0 : Fin 1).succ (X.σ 0 (a - X.δ 1 ε)) = a
          rw [δ_comp_σ_succ_apply, add_sub_cancel]
        · change d 0 (ε + X.σ 0 (a - X.δ 1 ε)) = b
          rw [map_add]
          change X.δ 0 ε + X.δ (0 : Fin 1).castSucc (X.σ 0 (a - X.δ 1 ε)) = b
          rw [δ_comp_σ_self_apply, ← add_sub_assoc, add_sub_right_comm, hε]
          abel
      left_inv := fun x => by induction x; rfl
      right_inv := fun q => by induction q using QuotientAddGroup.induction_on; rfl }

namespace SymmetricSpectrum

section

variable (A : Type u) [AddCommGroup A] (n : ℕ)

/-- The `k`-simplices of `A[Sⁿ]`, level `n` of `HA`, form an abelian group.
See more: Schwede, Symmetric spectra, Example 1.14.
Catalogue: ht-def-stable-cohomology-operation-3. -/
noncomputable instance eilenbergMacLane.addCommGroupObj (k : SimplexCategoryᵒᵖ) :
    AddCommGroup (((eilenbergMacLane A).X n).obj k) :=
  inferInstanceAs (AddCommGroup (ReducedLinearization A _ _))

/-- The simplicial operator `θ*` of `A[Sⁿ]` as an additive map.
See more: Schwede, Symmetric spectra, Example 1.14.
Catalogue: ht-def-stable-cohomology-operation-3. -/
noncomputable def eilenbergMacLane.mapAddHom {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') :
    ((eilenbergMacLane A).X n).obj k →+ ((eilenbergMacLane A).X n).obj k' :=
  ReducedLinearization.mapOf A (fun x => (sphereSpectrum.{u}.X n).map θ x)
    (NatTrans.naturality_apply (sphereSpectrum.{u}.base n) θ PUnit.unit).symm

end

end SymmetricSpectrum

section

variable (A : Type u) [AddCommGroup A] (n : ℕ)

/-- The `m`-simplices of `Map((L, K), (A[Sⁿ], 0))` as an additive subgroup of the
levelwise maps `(L × Δ[m])ₖ → A[Sⁿ]ₖ`: the natural ones vanishing on `K × Δ[m]`.
See more: Schwede, Symmetric spectra, Definition 10.5.
Catalogue: ht-def-stable-cohomology-operation-3. -/
noncomputable def relMappingSpaceAddSubgroup (f : Arrow SSet.{u}) (m : SimplexCategoryᵒᵖ) :
    AddSubgroup (∀ k : SimplexCategoryᵒᵖ, (f.right ⊗ stdSimplex.obj m.unop).obj k →
      ((SymmetricSpectrum.eilenbergMacLane A).X n).obj k) where
  carrier := {φ | (∀ ⦃k k'⦄ (θ : k ⟶ k') p, ((SymmetricSpectrum.eilenbergMacLane A).X n).map θ
      (φ k p) = φ k' ((f.right ⊗ stdSimplex.obj m.unop).map θ p)) ∧
    ∀ k p, φ k ((f.hom ▷ stdSimplex.obj m.unop).app k p) = 0}
  zero_mem' := ⟨fun _ _ θ _ => map_zero (SymmetricSpectrum.eilenbergMacLane.mapAddHom A n θ),
    fun _ _ => rfl⟩
  add_mem' hφ hψ := ⟨fun _ _ θ p =>
      (map_add (SymmetricSpectrum.eilenbergMacLane.mapAddHom A n θ) _ _).trans
        (congrArg₂ (· + ·) (hφ.1 θ p) (hψ.1 θ p)),
    fun k p => (congrArg₂ (· + ·) (hφ.2 k p) (hψ.2 k p)).trans (add_zero 0)⟩
  neg_mem' hφ := ⟨fun _ _ θ p =>
      (map_neg (SymmetricSpectrum.eilenbergMacLane.mapAddHom A n θ) _).trans
        (congrArg Neg.neg (hφ.1 θ p)),
    fun k p => (congrArg Neg.neg (hφ.2 k p)).trans neg_zero⟩

/-- `Map((L, K), (A[Sⁿ], 0))ₘ` is the subgroup `relMappingSpaceAddSubgroup`.
See more: Schwede, Symmetric spectra, Definition 10.5.
Catalogue: ht-def-stable-cohomology-operation-3. -/
noncomputable def relMappingSpaceEquiv (f : Arrow SSet.{u}) (m : SimplexCategoryᵒᵖ) :
    (relMappingSpace f ((SymmetricSpectrum.eilenbergMacLane A).pointedLevel n)).obj m ≃
      relMappingSpaceAddSubgroup A n f m where
  toFun g := ⟨fun k p => g.1.app k p, fun _ _ θ p => (NatTrans.naturality_apply g.1 θ p).symm,
    fun k p => ConcreteCategory.congr_hom (NatTrans.congr_app g.2 k) p⟩
  invFun φ := ⟨{ app k := TypeCat.ofHom (φ.1 k)
                 naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun p => (φ.2.1 θ p).symm },
    NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun p => φ.2.2 k p)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The abelian group of `m`-simplices of `Map((L, K), (A[Sⁿ], 0))`, by levelwise addition.
See more: Schwede, Symmetric spectra, Definition 10.5.
Catalogue: ht-def-stable-cohomology-operation-3. -/
noncomputable instance relMappingSpace.addCommGroupObj (f : Arrow SSet.{u})
    (m : SimplexCategoryᵒᵖ) :
    AddCommGroup ((relMappingSpace f ((SymmetricSpectrum.eilenbergMacLane A).pointedLevel n)).obj m) :=
  (relMappingSpaceEquiv A n f m).addCommGroup

/-- `Hⁿ(L, K; A) = π₀ Map((L, K), (A[Sⁿ], 0))` is an abelian group.
See more: Schwede, Symmetric spectra, Definition 10.5.
Catalogue: ht-def-stable-cohomology-operation-3. -/
noncomputable instance relMappingSpace.addCommGroupπ₀ (f : Arrow SSet.{u}) :
    AddCommGroup (π₀ (relMappingSpace f ((SymmetricSpectrum.eilenbergMacLane A).pointedLevel n))) :=
  π₀.addCommGroup _ fun _ _ _ _ _ =>
    Subtype.ext (NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl))

end

end SSet

namespace PointedSSet

/-- `H̃ⁿ(X; A) = Hⁿ(X, ∗; A) = π₀ Map_∗(X, A[Sⁿ])`, as a set-valued functor.
See more: Schwede, Symmetric spectra, Definition 10.5.
Catalogue: ht-def-stable-cohomology-operation-3. -/
noncomputable def reducedCohomology (A : Type u) [AddCommGroup A] (n : ℕ) :
    PointedSSet.{u}ᵒᵖ ⥤ Type u :=
  AlgebraicTopology.reducedCohomology (𝟙_ SSet.{u}) (SSet.relativeCohomology A n)

/-- The suspension `H̃ⁿ(X; A) → H̃ⁿ⁺¹(X ∧ S¹; A)`, `[g] ↦ [σ ∘ (g ∧ S¹)]`.
See more: Schwede, Symmetric spectra, Definition 10.5.
Catalogue: ht-def-stable-cohomology-operation-3. -/
noncomputable def cohomologySuspension (A : Type u) [AddCommGroup A] (n : ℕ) (X : PointedSSet.{u}) :
    (reducedCohomology A n).obj (op X) → (reducedCohomology A (n + 1)).obj (op X.smashCircle) :=
  SSet.mapπ₀ ((SSet.SymmetricSpectrum.eilenbergMacLane A).circleSuspension n X)

/-- A stable cohomology operation of type `(A, B)` and degree `i`: reduced operations
`τₙ : H̃ⁿ(−; A) → H̃ⁱ⁺ⁿ(−; B)` on based simplicial sets, `n ≥ 0`, with
`τₙ₊₁(x × ι) = τₙ(x) × ι` in `H̃ⁱ⁺ⁿ⁺¹(X ∧ S¹; B)` for every based `X`.
See more: Schwede, Symmetric spectra, Definition 10.5.
Catalogue: ht-def-stable-cohomology-operation-3. -/
structure StableCohomologyOperation (A B : Type u) [AddCommGroup A] [AddCommGroup B] (i : ℕ) where
  /-- The reduced operation `τₙ` of type `(A, n, B, i + n)`. -/
  τ (n : ℕ) : reducedCohomology A n ⟶ reducedCohomology B (i + n)
  /-- Compatibility with the suspension isomorphisms. -/
  comm (n : ℕ) (X : PointedSSet.{u}) (x : (reducedCohomology A n).obj (op X)) :
    (τ (n + 1)).app (op X.smashCircle) (cohomologySuspension A n X x) =
      cohomologySuspension B (i + n) X ((τ n).app (op X) x)

section

variable (A B : Type u) [AddCommGroup A] [AddCommGroup B] (n i : ℕ)

/-- `H̃ⁿ(X; A) = π₀ Map_∗(X, A[Sⁿ])` is an abelian group, by levelwise addition of maps into
the simplicial abelian group `A[Sⁿ]`; `0` is the class of the constant map at the basepoint.
See more: Schwede, Symmetric spectra, Definition 10.5.
Catalogue: ht-def-stable-cohomology-operation-3. -/
noncomputable instance reducedCohomology.addCommGroup (X : PointedSSet.{u}) :
    AddCommGroup ((reducedCohomology A n).obj (op X)) :=
  inferInstanceAs (AddCommGroup (SSet.π₀ (SSet.relMappingSpace (Arrow.mk X.hom)
    ((SSet.SymmetricSpectrum.eilenbergMacLane A).pointedLevel n))))

/-- The restriction `φ^* : H̃ⁿ(Y; A) → H̃ⁿ(X; A)` along a based map `φ : X → Y`, additive.
See more: Schwede, Symmetric spectra, Definition 10.5.
Catalogue: ht-def-stable-cohomology-operation-3. -/
noncomputable def reducedCohomology.mapAddHom {X Y : PointedSSet.{u}} (φ : X ⟶ Y) :
    (reducedCohomology A n).obj (op Y) →+ (reducedCohomology A n).obj (op X) :=
  AddMonoidHom.mk' ((reducedCohomology A n).map φ.op) fun a b => by
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective a
    obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective b
    exact congrArg SSet.π₀.mk (Subtype.ext (NatTrans.ext (funext fun _ =>
      ConcreteCategory.hom_ext _ _ fun _ => rfl)))

/-- The families `τₙ(X) : H̃ⁿ(X; A) → H̃ⁱ⁺ⁿ(X; B)` natural in `X` and commuting with the
suspension, an additive subgroup of all families under pointwise addition (the suspension
`[g] ↦ [σ ∘ (g ∧ S¹)]` is additive since `σ` of `HB` is).
See more: Schwede, Symmetric spectra, Definition 10.5.
Catalogue: ht-def-stable-cohomology-operation-3. -/
noncomputable def stableCohomologyOperationAddSubgroup :
    AddSubgroup (∀ (n : ℕ) (X : PointedSSet.{u}), (reducedCohomology A n).obj (op X) →
      (reducedCohomology B (i + n)).obj (op X)) :=
  have hσ (m : ℕ) (X : PointedSSet.{u}) (a b : (reducedCohomology B m).obj (op X)) :
      cohomologySuspension B m X (a + b) =
        cohomologySuspension B m X a + cohomologySuspension B m X b := by
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective a
    obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective b
    refine congrArg SSet.π₀.mk (Subtype.ext (NatTrans.ext (funext fun k =>
      ConcreteCategory.hom_ext _ _ fun ⟨z, s⟩ => ?_)))
    induction z using Quotient.ind with | _ p => ?_
    exact map_add (ReducedLinearization.mapOf B (fun w =>
      (SSet.SymmetricSpectrum.sphereSpectrum.{u}.σ m).app k ⟨w, p.2 0⟩)
      (ConcreteCategory.congr_hom (NatTrans.congr_app
        (SSet.SymmetricSpectrum.sphereSpectrum.{u}.σ_base m) k) ⟨PUnit.unit, p.2 0⟩)) _ _
  let σh (m : ℕ) (X : PointedSSet.{u}) := AddMonoidHom.mk' (cohomologySuspension B m X) (hσ m X)
  { carrier := {F | (∀ (n : ℕ) ⦃X Y : PointedSSet.{u}⦄ (φ : X ⟶ Y)
        (x : (reducedCohomology A n).obj (op Y)),
        F n X ((reducedCohomology A n).map φ.op x) =
          (reducedCohomology B (i + n)).map φ.op (F n Y x)) ∧
      ∀ (n : ℕ) (X : PointedSSet.{u}) (x : (reducedCohomology A n).obj (op X)),
        (F (n + 1) X.smashCircle (cohomologySuspension A n X x) :
          (reducedCohomology B (i + n + 1)).obj (op X.smashCircle)) =
        cohomologySuspension B (i + n) X (F n X x)}
    zero_mem' := ⟨fun n _ _ φ _ => (map_zero (reducedCohomology.mapAddHom B (i + n) φ)).symm,
      fun n X _ => (map_zero (σh (i + n) X)).symm⟩
    add_mem' hF hG := ⟨fun n _ _ φ x => ((congrArg₂ (· + ·) (hF.1 n φ x) (hG.1 n φ x)).trans
        (map_add (reducedCohomology.mapAddHom B (i + n) φ) _ _).symm),
      fun n X x => (congrArg₂ (· + ·) (hF.2 n X x) (hG.2 n X x)).trans
        (map_add (σh (i + n) X) _ _).symm⟩
    neg_mem' hF := ⟨fun n _ _ φ x => (congrArg Neg.neg (hF.1 n φ x)).trans
        (map_neg (reducedCohomology.mapAddHom B (i + n) φ) _).symm,
      fun n X x => (congrArg Neg.neg (hF.2 n X x)).trans (map_neg (σh (i + n) X) _).symm⟩ }

/-- A stable operation is a family in `stableCohomologyOperationAddSubgroup`.
See more: Schwede, Symmetric spectra, Definition 10.5.
Catalogue: ht-def-stable-cohomology-operation-3. -/
noncomputable def stableCohomologyOperationEquiv :
    StableCohomologyOperation A B i ≃ stableCohomologyOperationAddSubgroup A B i where
  toFun s := ⟨fun n X x => (s.τ n).app (op X) x,
    fun n _ _ φ x => NatTrans.naturality_apply (s.τ n) φ.op x, s.comm⟩
  invFun F :=
    { τ n := { app X := TypeCat.ofHom (F.1 n X.unop)
               naturality _ _ φ := ConcreteCategory.hom_ext _ _ fun x => F.2.1 n φ.unop x }
      comm := F.2.2 }
  left_inv _ := rfl
  right_inv _ := rfl

/-- The abelian group `StOp(A, B, i)` of stable operations, under pointwise addition
`(τ + τ')ₙ(x) = τₙ(x) + τ'ₙ(x)` in `H̃ⁱ⁺ⁿ(X; B)`.
See more: Schwede, Symmetric spectra, Definition 10.5.
Catalogue: ht-def-stable-cohomology-operation-3. -/
noncomputable instance StableCohomologyOperation.addCommGroup :
    AddCommGroup (StableCohomologyOperation A B i) :=
  (stableCohomologyOperationEquiv A B i).addCommGroup

end

end PointedSSet

namespace SSet.SymmetricSpectrum.GradedHom

/-- The evaluation map `ev : [HA, HB]ᵢ → StOp(A, B, i)` on a degree-`i` map `f : HA → HB`
(strict representatives): `ev(f)ₙ[g] = [fₙ ∘ g]` for `g : X → A[Sⁿ]`.
See more: Schwede, Symmetric spectra, §10, unnumbered (between Definition 10.5 and Theorem 10.6).
Catalogue: ht-con-evaluation-map-from-graded-morphisms-of-eilenberg-maclane-sp. -/
noncomputable def evaluation {A B : Type u} [AddCommGroup A] [AddCommGroup B] {i : ℕ}
    (f : (eilenbergMacLane A).GradedHom (eilenbergMacLane B) i) :
    PointedSSet.StableCohomologyOperation A B i where
  τ n := Functor.whiskerLeft (Under.toArrow (𝟙_ SSet.{u})).op
    (Functor.whiskerRight (relMappingSpacePost (Under.homMk (f.app n) (f.base n))) π₀Functor)
  comm n X x := by
    have sq : (eilenbergMacLane A).circleSuspension n X ≫
        (relMappingSpacePost (Under.homMk (f.app (n + 1)) (f.base (n + 1)))).app
          (op (Arrow.mk X.smashCircle.hom)) =
        (relMappingSpacePost (Under.homMk (f.app n) (f.base n))).app (op (Arrow.mk X.hom)) ≫
          (eilenbergMacLane B).circleSuspension (i + n) X := by
      refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun g => Subtype.ext
        (NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨z, s⟩ => ?_)))
      induction z using Quotient.ind with | _ p => ?_
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app (f.σ n) k)
        ⟨g.1.app k ⟨p.1, s⟩, p.2 0⟩
      change (f.app (n + 1)).app k ((SSet.SymmetricSpectrum.σ _ n).app k
          ⟨g.1.app k ⟨p.1, s⟩, p.2 0⟩) =
        (SSet.SymmetricSpectrum.σ _ (i + n)).app k ⟨(f.app n).app k (g.1.app k ⟨p.1, s⟩), p.2 0⟩
      exact h
    exact (mapπ₀_comp_apply _ _ x).symm.trans
      ((congrArg (fun g => mapπ₀ g x) sq).trans (mapπ₀_comp_apply _ _ x))

end SSet.SymmetricSpectrum.GradedHom
