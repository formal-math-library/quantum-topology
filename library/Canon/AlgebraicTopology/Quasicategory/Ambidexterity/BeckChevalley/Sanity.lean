import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.BeckChevalley
import Canon.AlgebraicTopology.Quasicategory.ExactFunctor.Sanity
import Canon.InfinityCat.SymmetricMonoidal.Sanity
import Canon.Models.ChaoticNerve.Falsifier
import Canon.Models.NervePullbackSquare
import Canon.Models.FurtherNotions.LoopSquare.Cones
import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.FamiliesBeckChevalley
import Canon.Lemmas.HigherCat.TwoCocyclesKan
import Canon.Lemmas.InfinityCat.FiberSimplices
import Canon.Lemmas.InfinityCat.TwoCells
import Canon.Lemmas.Quasicategory.ChainColimit
import Canon.Lemmas.SatakeTheory.NerveCartesian
import Canon.Lemmas.SSet.CoconeSpaceNerve
import Canon.Lemmas.SSet.ContractibleCompact
import Canon.Lemmas.SSet.ContractibleKan
import Canon.Lemmas.SSet.HomSpaceEdgeHomotopy
import Canon.Lemmas.SSet.HomSpaceKanComplex
import Canon.Lemmas.SSet.HomSpaceNerve
import Canon.Lemmas.SSet.HornStdSimplex
import Canon.Lemmas.SSet.NerveSquare
import Canon.Lemmas.Quasicategory.SliceUnderApex
import Canon.Lemmas.SSet.HomSpaceTwoCocycles
import Canon.Models.NerveConeConverse
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.ZMod.Defs
import Mathlib.CategoryTheory.Limits.Types.Products

universe u

section
open CategoryTheory Bicategory

/-- If a transport is the unit followed by a second one, the second is the first
followed by the counit (right triangle identity). -/
theorem SSet.AmbiBCSanity.counit_of_unit {B : Type*} [Bicategory B] {a b e : B} {l : a ⟶ b}
    {r : b ⟶ a} (adj : l ⊣ r) {S : a ⟶ e} {T : b ⟶ e} (Q : r ≫ S ⟶ T) :
    r ◁ ((λ_ S).inv ≫ adj.unit ▷ S ≫ (α_ l r S).hom ≫ l ◁ Q) ≫ (α_ r l T).inv ≫
      adj.counit ▷ T ≫ (λ_ T).hom = Q := by
  calc _ = 𝟙 _ ⊗≫ (r ◁ adj.unit) ▷ S ⊗≫ ((r ≫ l) ◁ Q ≫ adj.counit ▷ T) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ rightZigzag adj.unit adj.counit ▷ S ⊗≫ Q ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; bicategory
    _ = _ := by rw [adj.right_triangle]; bicategory

end

open CategoryTheory SimplicialCategory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Limits Simplicial Opposite

namespace SSet

open ExactFunctorSanity

variable {C X : SSet.{u}}

/-- The identity of a simplicial set is an inner fibration (helper instance). -/
instance innerFibration_id' (X : SSet.{u}) : InnerFibration (𝟙 X) :=
  ⟨innerFibrations.id_mem X⟩

/-- Degenerate case: the fiber of the identity `𝟙 X` over any vertex is a point. -/
theorem fiberQCat_id_iso (X : SSet.{u}) (x : X _⦋0⦌) :
    Nonempty ((fiberQCat (𝟙 X) x).obj ≅ Δ[0]) :=
  ⟨asIso (pullback.snd (𝟙 X) (const x))⟩

/-- Degenerate case: the fiber of a map `q : C ⟶ Δ[0]` over the unique vertex is all of `C`. -/
theorem fiberQCat_toPoint_iso (q : C ⟶ Δ[0]) [InnerFibration q] (x : (Δ[0] : SSet.{u}) _⦋0⦌) :
    Nonempty ((fiberQCat q x).obj ≅ C) := by
  have : IsIso (const (X := Δ[0]) x) := by
    rw [SSet.stdSimplex.isTerminalObj₀.hom_ext (const x) (𝟙 _)]
    infer_instance
  exact ⟨asIso (pullback.fst q (const x))⟩

/-! ### The fiber over a vertex

`fiber q x` is read for any map of simplicial sets; the source takes it for a coCartesian
fibration of ∞-operads. The tests below describe it simplex by simplex, compute it for the
identity, for maps to a point, for constant maps, for a vertex inclusion (where it depends on
the vertex) and for a projection, and show that fibers of a product of maps are the products of
the fibers. The fibers of symmetric monoidal ∞-categories, their splitting and their tensor
functors are in the next section; transport between the fibers of a fibration that is both
coCartesian and Cartesian is tested in the model `NatModel` further down. -/

/-- Degenerate case: the fiber of the identity `𝟙 X` over any vertex is a point. -/
theorem fiber_id_iso (X : SSet.{u}) (x : X _⦋0⦌) : Nonempty (fiber (𝟙 X) x ≅ Δ[0]) :=
  ⟨asIso (pullback.snd (𝟙 X) (const x))⟩

/-- Degenerate case: the fiber of a map to the point is the whole source. -/
theorem fiber_toPoint_iso (q : C ⟶ Δ[0]) (x : (Δ[0] : SSet.{u}) _⦋0⦌) :
    Nonempty (fiber q x ≅ C) := by
  have : IsIso (const (X := Δ[0]) x) := by
    rw [SSet.stdSimplex.isTerminalObj₀.hom_ext (const x) (𝟙 _)]
    infer_instance
  exact ⟨asIso (pullback.fst q (const x))⟩

/-- The simplices of the fiber of `q` over `x` are the simplices of `C` lying over the constant
simplex at `x`. -/
theorem exists_fiber_simplex_iff (q : C ⟶ X) (x : X _⦋0⦌) {n : ℕ} (s : C _⦋n⦌) :
    (∃ c : (fiber q x) _⦋n⦌, (pullback.fst q (const x)).app _ c = s) ↔
      yonedaEquiv.symm s ≫ q = const x :=
  SSet.exists_simplex_fiber_iff q x s

/-- Each simplex of `C` over the constant simplex at `x` is counted once in the fiber: a simplex
of the fiber is determined by its image in `C`. -/
theorem fiber_simplex_injective (q : C ⟶ X) (x : X _⦋0⦌) (n : ℕ) :
    Function.Injective fun c : (fiber q x) _⦋n⦌ => (pullback.fst q (const x)).app _ c :=
  SSet.fiber_fst_app_injective q x n

/-- The vertices of the fiber of `q` over `x` are the vertices of `C` that `q` sends to `x`. -/
theorem exists_fiber_vertex_iff (q : C ⟶ X) (x : X _⦋0⦌) (c : C _⦋0⦌) :
    (∃ v : (fiber q x) _⦋0⦌, (pullback.fst q (const x)).app _ v = c) ↔ q.app _ c = x :=
  SSet.exists_vertex_fiber_iff q x c

/-- The fiber depends on the vertex: over a vertex that `q` does not reach it is empty. -/
theorem isEmpty_fiber_of_forall_ne (q : C ⟶ X) (x : X _⦋0⦌) (h : ∀ c : C _⦋0⦌, q.app _ c ≠ x)
    (n : ℕ) : IsEmpty ((fiber q x) _⦋n⦌) := by
  refine ⟨fun s => ?_⟩
  let v : (fiber q x) _⦋0⦌ := (fiber q x).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op s
  exact h _ ((exists_fiber_vertex_iff q x _).1 ⟨v, rfl⟩)

/-- The vertex `0 : Δ[0] ⟶ Δ[1]` has a point as fiber over `0` and the empty simplicial set as
fiber over `1`. -/
theorem fiber_vertex_zero_stdSimplex_one :
    Nonempty (fiber (const (SSet.stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1])
      (SSet.stdSimplex.obj₀Equiv.symm 0) ≅ Δ[0]) ∧
    ∀ n : ℕ, IsEmpty ((fiber (const (SSet.stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1])
      (SSet.stdSimplex.obj₀Equiv.symm 1)) _⦋n⦌) := by
  refine ⟨⟨?_⟩, fun n => isEmpty_fiber_of_forall_ne _ _ (fun c hc => ?_) n⟩
  · exact
      { hom := pullback.snd _ _
        inv := pullback.lift (𝟙 _) (𝟙 _) rfl
        hom_inv_id := by
          apply pullback.hom_ext
          · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
          · rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.id_comp]
        inv_hom_id := pullback.lift_snd _ _ _ }
  · have h := congrArg (fun s : (Δ[1] : SSet.{u}) _⦋0⦌ => s 0) hc
    change (0 : Fin 2) = 1 at h
    exact absurd h (by decide)

/-- The fiber of a constant map over its value is the whole source. -/
theorem fiber_const_iso (K : SSet.{u}) (x : X _⦋0⦌) :
    Nonempty (fiber (const x : K ⟶ X) x ≅ K) :=
  ⟨{ hom := pullback.fst (const x) (const x)
     inv := pullback.lift (𝟙 K) (SSet.stdSimplex.isTerminalObj₀.from K) (by
      rw [Category.id_comp, comp_const])
     hom_inv_id := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, Category.id_comp, Category.comp_id]
      · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
     inv_hom_id := pullback.lift_fst _ _ _ }⟩

/-- A trivial family: every fiber of the projection `F ⊗ X ⟶ X` is `F`. -/
theorem fiber_snd_iso (F X : SSet.{u}) (x : X _⦋0⦌) : Nonempty (fiber (snd F X) x ≅ F) :=
  ⟨{ hom := pullback.fst (snd F X) (const x) ≫ fst F X
     inv := pullback.lift (lift (𝟙 F) (const x)) (SSet.stdSimplex.isTerminalObj₀.from F) (by
      rw [lift_snd, comp_const])
     hom_inv_id := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, lift_fst, Category.comp_id]
        · rw [Category.assoc, lift_snd, comp_const, pullback.condition, comp_const]
      · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
     inv_hom_id := by rw [pullback.lift_fst_assoc, lift_fst] }⟩

/-- The constant map at the vertex of a product with components `x₁`, `x₂`. -/
lemma AmbiBCSanity.const_pair_fst {X₁ X₂ : SSet.{u}} (x₁ : X₁ _⦋0⦌) (x₂ : X₂ _⦋0⦌) :
    const (X := Δ[0]) (yonedaEquiv (lift (yonedaEquiv.symm x₁) (yonedaEquiv.symm x₂))) ≫
      fst X₁ X₂ = const x₁ := by
  rw [const_comp, ← yonedaEquiv_comp, lift_fst, Equiv.apply_symm_apply]

/-- The second component of the same constant map. -/
lemma AmbiBCSanity.const_pair_snd {X₁ X₂ : SSet.{u}} (x₁ : X₁ _⦋0⦌) (x₂ : X₂ _⦋0⦌) :
    const (X := Δ[0]) (yonedaEquiv (lift (yonedaEquiv.symm x₁) (yonedaEquiv.symm x₂))) ≫
      snd X₁ X₂ = const x₂ := by
  rw [const_comp, ← yonedaEquiv_comp, lift_snd, Equiv.apply_symm_apply]

open AmbiBCSanity in
/-- Fibers commute with products: the fiber of `q₁ ⊗ₘ q₂` over the vertex with components
`x₁` and `x₂` is the product of the fiber of `q₁` over `x₁` and the fiber of `q₂` over `x₂`. -/
theorem fiber_tensorHom_iso {C₁ C₂ X₁ X₂ : SSet.{u}} (q₁ : C₁ ⟶ X₁) (q₂ : C₂ ⟶ X₂)
    (x₁ : X₁ _⦋0⦌) (x₂ : X₂ _⦋0⦌) :
    Nonempty (fiber (q₁ ⊗ₘ q₂)
        (yonedaEquiv (lift (yonedaEquiv.symm x₁) (yonedaEquiv.symm x₂))) ≅
      fiber q₁ x₁ ⊗ fiber q₂ x₂) := by
  set v := yonedaEquiv (lift (yonedaEquiv.symm x₁) (yonedaEquiv.symm x₂)) with hv
  have h₁ : (pullback.fst (q₁ ⊗ₘ q₂) (const (X := Δ[0]) v) ≫ fst C₁ C₂) ≫ q₁ =
      pullback.snd (q₁ ⊗ₘ q₂) (const (X := Δ[0]) v) ≫ const x₁ := by
    rw [Category.assoc, ← tensorHom_fst, ← Category.assoc, pullback.condition, Category.assoc,
      const_pair_fst]
  have h₂ : (pullback.fst (q₁ ⊗ₘ q₂) (const (X := Δ[0]) v) ≫ snd C₁ C₂) ≫ q₂ =
      pullback.snd (q₁ ⊗ₘ q₂) (const (X := Δ[0]) v) ≫ const x₂ := by
    rw [Category.assoc, ← tensorHom_snd, ← Category.assoc, pullback.condition, Category.assoc,
      const_pair_snd]
  have h₃ : (pullback.fst q₁ (const (X := Δ[0]) x₁) ⊗ₘ pullback.fst q₂ (const (X := Δ[0]) x₂)) ≫
      (q₁ ⊗ₘ q₂) = SSet.stdSimplex.isTerminalObj₀.from _ ≫ const v := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, tensorHom_fst, tensorHom_fst_assoc, pullback.condition,
        Category.assoc, const_pair_fst, comp_const, comp_const, comp_const]
    · rw [Category.assoc, tensorHom_snd, tensorHom_snd_assoc, pullback.condition,
        Category.assoc, const_pair_snd, comp_const, comp_const, comp_const]
  refine ⟨{ hom := lift (pullback.lift _ _ h₁) (pullback.lift _ _ h₂)
            inv := pullback.lift _ _ h₃
            hom_inv_id := ?_
            inv_hom_id := ?_ }⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, tensorHom_fst, lift_fst_assoc, pullback.lift_fst]
      · rw [Category.assoc, tensorHom_snd, lift_snd_assoc, pullback.lift_fst]
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  · apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.id_comp]
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, tensorHom_fst]
      · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    · rw [Category.assoc, lift_snd, Category.id_comp]
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, tensorHom_snd]
      · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-! ### Fibers of symmetric monoidal ∞-categories

The source takes the fibers of a coCartesian fibration of ∞-operads `p : C⊗ ⟶ O⊗`, splits the
fiber over `X ≃ (X₁, …, Xₙ)` as the product of the fibers over the `Xᵢ`, and has tensor functors
between fibers. The tests below take `O⊗ = N(Fin_*)`. The pullback `fiber p x` is the subcomplex
`InfinityCat.fibre p x`, and coCartesian edges are those of `InfinityCat.IsCoCartesianEdge`. For
every symmetric monoidal ∞-category the transports along the maps `ρⁱ` exhibit the fiber over
`⟨n⟩` as the `n`-fold product of the fiber over `⟨1⟩`. For a commutative monoid `M` the fiber
over `⟨n⟩` is the discrete simplicial set on `Mⁿ`, transport along `ρⁱ` is the `i`-th coordinate
and transport along the fold map `⟨2⟩ ⟶ ⟨1⟩` is the multiplication. For the truth values the
fibers are nerves of families of propositions ordered by implication, and transport is
disjunction. -/

/-- The horn-filling condition of `IsCocartesianEdge`, stated with lifts in commutative squares,
is the condition of `InfinityCat.IsCoCartesianEdge`, stated with extensions of horns. -/
theorem isCocartesianEdge_iff_isCoCartesianEdge (q : C ⟶ X) (e : C _⦋1⦌) :
    IsCocartesianEdge q e ↔ InfinityCat.IsCoCartesianEdge q e := by
  constructor
  · intro h n σ₀ τ hτ hσ₀
    obtain ⟨⟨l⟩⟩ := h n σ₀ τ hσ₀ ⟨hτ⟩
    exact ⟨l.l, l.fac_left, l.fac_right⟩
  · intro h n σ τ hσ sq
    obtain ⟨l, h₁, h₂⟩ := h n σ τ sq.w hσ
    exact ⟨⟨⟨l, h₁, h₂⟩⟩⟩

/-- An edge is Cartesian exactly when its opposite is coCartesian for the map of opposites. -/
theorem isCartesianEdge_iff_isCocartesianEdge_op (q : C ⟶ X) (e : C _⦋1⦌) :
    IsCartesianEdge q e ↔ IsCocartesianEdge (opFunctor.map q) (opObjEquiv.symm e) :=
  (InfinityCat.isCartesianEdge_iff_isCoCartesianEdge_op e).trans
    (isCocartesianEdge_iff_isCoCartesianEdge _ _).symm

universe vNM in
/-- For the nerve of a functor `P : E ⥤ B`, the edge of a morphism `f` is coCartesian exactly
when `f` is a coCartesian morphism of ordinary category theory: every `g` out of the source of
`f` whose image factors through `P f` factors uniquely through `f` over the given factor. -/
theorem isCocartesianEdge_nerveMap_mk₁_iff {E B : Type u} [Category.{vNM} E] [Category.{vNM} B]
    (P : E ⥤ B) {x y : E} (f : x ⟶ y) :
    IsCocartesianEdge (nerveMap P) (ComposableArrows.mk₁ f) ↔
      ∀ ⦃z : E⦄ (g : x ⟶ z) (w : P.obj y ⟶ P.obj z), P.map f ≫ w = P.map g →
        ∃! h : y ⟶ z, P.map h = w ∧ f ≫ h = g :=
  (isCocartesianEdge_iff_isCoCartesianEdge _ _).trans
    (InfinityCat.isCoCartesianEdge_nerveMap_mk₁_iff P f)

universe vNM in
/-- For the nerve of a functor `P : E ⥤ B`, the edge of a morphism `f` is Cartesian exactly when
`f` is a Cartesian morphism of ordinary category theory: every `g` into the target of `f` whose
image factors through `P f` factors uniquely through `f` over the given factor. -/
theorem isCartesianEdge_nerveMap_mk₁_iff {E B : Type u} [Category.{vNM} E] [Category.{vNM} B]
    (P : E ⥤ B) {x y : E} (f : x ⟶ y) :
    IsCartesianEdge (nerveMap P) (ComposableArrows.mk₁ f) ↔
      ∀ ⦃z : E⦄ (g : z ⟶ y) (w : P.obj z ⟶ P.obj x), w ≫ P.map f = P.map g →
        ∃! h : z ⟶ x, P.map h = w ∧ h ≫ f = g :=
  SatakeTheory.isCartesianEdge_nerveMap_mk₁_iff P f

/-- The projection of the pullback `fiber q x` to `C` lands in the subcomplex of simplices over
the degeneracies of `x`. -/
lemma AmbiBCSanity.range_fst_le_fibre (q : C ⟶ X) (x : X _⦋0⦌) :
    Subcomplex.range (pullback.fst q (const (X := Δ[0]) x)) ≤ InfinityCat.fibre q x := by
  rintro n _ ⟨c, rfl⟩
  change q.app n ((pullback.fst q (const x)).app n c) ∈ (Subcomplex.ofSimplex x).obj n
  rw [Subcomplex.mem_ofSimplex_obj_iff]
  refine ⟨n.unop.const ⦋0⦌ 0, ?_⟩
  exact (congrArg (fun φ => φ.app n c)
    (pullback.condition (f := q) (g := const (X := Δ[0]) x))).symm

/-- The fiber as a pullback is the fibre as a subcomplex of the source. -/
noncomputable def AmbiBCSanity.fiberIsoFibre (q : C ⟶ X) (x : X _⦋0⦌) :
    fiber q x ≅ (InfinityCat.fibre q x : SSet.{u}) where
  hom := Subcomplex.lift (pullback.fst q (const x)) (AmbiBCSanity.range_fst_le_fibre q x)
  inv := pullback.lift (InfinityCat.fibre q x).ι (SSet.stdSimplex.isTerminalObj₀.from _) (by
    ext n ⟨s, hs⟩
    obtain ⟨f, hf⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hs
    obtain rfl := Subsingleton.elim f (n.unop.const ⦋0⦌ 0)
    exact hf.symm)
  hom_inv_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Subcomplex.lift_ι, Category.id_comp]
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  inv_hom_id := by
    rw [← cancel_mono (InfinityCat.fibre q x).ι, Category.assoc, Subcomplex.lift_ι,
      pullback.lift_fst, Category.id_comp]

/-- The isomorphism to the subcomplex commutes with the maps to the source. -/
lemma AmbiBCSanity.fiberIsoFibre_hom_ι (q : C ⟶ X) (x : X _⦋0⦌) :
    (AmbiBCSanity.fiberIsoFibre q x).hom ≫ (InfinityCat.fibre q x).ι = pullback.fst q (const x) :=
  rfl

/-- The isomorphism from the subcomplex commutes with the maps to the source. -/
lemma AmbiBCSanity.fiberIsoFibre_inv_fst (q : C ⟶ X) (x : X _⦋0⦌) :
    (AmbiBCSanity.fiberIsoFibre q x).inv ≫ pullback.fst q (const x) = (InfinityCat.fibre q x).ι :=
  pullback.lift_fst _ _ _

/-- The pullback `fiber q x` is isomorphic to the subcomplex `InfinityCat.fibre q x` of the
simplices of `C` lying over the degeneracies of `x`. -/
theorem fiber_iso_fibre (q : C ⟶ X) (x : X _⦋0⦌) :
    Nonempty (fiber q x ≅ (InfinityCat.fibre q x : SSet.{u})) :=
  ⟨AmbiBCSanity.fiberIsoFibre q x⟩

/-- A map `T` between fibers is a transport along the edge `f` if there is a transformation over
`f`, with `p`-coCartesian components, from the inclusion of the fiber over `s` to `T` followed by
the inclusion of the fiber over `t`. -/
def AmbiBCSanity.IsTransport (p : C ⟶ X) {s t : X _⦋0⦌} (f : Edge s t)
    (T : fiber p s ⟶ fiber p t) : Prop :=
  ∃ h : fiber p s ⊗ Δ[1] ⟶ C, h ≫ p = snd _ _ ≫ yonedaEquiv.symm f.edge ∧
    (∀ k : (fiber p s) _⦋0⦌, IsCocartesianEdge p (yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ h))) ∧
    ι₀ ≫ h = pullback.fst p (const s) ∧ ι₁ ≫ h = T ≫ pullback.fst p (const t)

/-- A functor associated to an edge, between the subcomplex fibres, gives a transport between
the pullback fibers. -/
lemma AmbiBCSanity.isTransport_of_isAssociatedFunctor {p : C ⟶ X} {s t : X _⦋0⦌} {f : Edge s t}
    {F : (InfinityCat.fibre p s : SSet.{u}) ⟶ (InfinityCat.fibre p t : SSet.{u})}
    (hF : InfinityCat.IsAssociatedFunctor p f F) :
    AmbiBCSanity.IsTransport p f ((AmbiBCSanity.fiberIsoFibre p s).hom ≫ F ≫
      (AmbiBCSanity.fiberIsoFibre p t).inv) := by
  obtain ⟨h, ⟨h₁, h₂⟩, h₃, h₄⟩ := hF
  refine ⟨(AmbiBCSanity.fiberIsoFibre p s).hom ▷ Δ[1] ≫ h, ?_, fun k => ?_, ?_, ?_⟩
  · rw [Category.assoc, h₁, whiskerRight_snd_assoc]
  · have e : lift (const k) (𝟙 Δ[1]) ≫ (AmbiBCSanity.fiberIsoFibre p s).hom ▷ Δ[1] ≫ h =
        lift (const ((AmbiBCSanity.fiberIsoFibre p s).hom.app _ k)) (𝟙 Δ[1]) ≫ h := by
      rw [← Category.assoc, lift_whiskerRight, const_comp]
    rw [e]
    exact (isCocartesianEdge_iff_isCoCartesianEdge _ _).2 (h₂ _)
  · rw [ι₀_comp_assoc, h₃, AmbiBCSanity.fiberIsoFibre_hom_ι]
  · rw [ι₁_comp_assoc, h₄, Category.assoc, Category.assoc, AmbiBCSanity.fiberIsoFibre_inv_fst]

/-- A transport between the pullback fibers gives a functor associated to the edge, between the
subcomplex fibres. -/
lemma AmbiBCSanity.isAssociatedFunctor_of_isTransport {p : C ⟶ X} {s t : X _⦋0⦌} {f : Edge s t}
    {T : fiber p s ⟶ fiber p t} (hT : AmbiBCSanity.IsTransport p f T) :
    InfinityCat.IsAssociatedFunctor p f ((AmbiBCSanity.fiberIsoFibre p s).inv ≫ T ≫
      (AmbiBCSanity.fiberIsoFibre p t).hom) := by
  obtain ⟨h, h₁, h₂, h₃, h₄⟩ := hT
  refine ⟨(AmbiBCSanity.fiberIsoFibre p s).inv ▷ Δ[1] ≫ h, ⟨?_, fun k => ?_⟩, ?_, ?_⟩
  · rw [Category.assoc, h₁, whiskerRight_snd_assoc]
  · have e : lift (const k) (𝟙 Δ[1]) ≫ (AmbiBCSanity.fiberIsoFibre p s).inv ▷ Δ[1] ≫ h =
        lift (const ((AmbiBCSanity.fiberIsoFibre p s).inv.app _ k)) (𝟙 Δ[1]) ≫ h := by
      rw [← Category.assoc, lift_whiskerRight, const_comp]
    rw [e]
    exact (isCocartesianEdge_iff_isCoCartesianEdge _ _).1 (h₂ _)
  · rw [ι₀_comp_assoc, h₃, AmbiBCSanity.fiberIsoFibre_inv_fst]
  · rw [ι₁_comp_assoc, h₄, Category.assoc, Category.assoc, AmbiBCSanity.fiberIsoFibre_hom_ι]

/-- A map between two objects is recovered from its conjugate by two isomorphisms. -/
lemma AmbiBCSanity.eq_conj_conj {A A' B B' : SSet.{u}} (a : A ≅ A') (b : B ≅ B') (T : A ⟶ B) :
    T = a.hom ≫ (a.inv ≫ T ≫ b.hom) ≫ b.inv := by
  simp

/-- The splitting of the source over `N(Fin_*)`: for a symmetric monoidal ∞-category `p`, there
are transports along the edges `ρⁱ : ⟨n⟩ ⟶ ⟨1⟩` whose product is an equivalence from the fiber
over `⟨n⟩` to the `n`-fold product of the fiber over `⟨1⟩`. -/
theorem exists_isTransport_rho_isEquivalence (p : C ⟶ InfinityCat.NFin.{u})
    [InfinityCat.IsSymmetricMonoidal p] (n : ℕ) :
    ∃ F : Fin n → (fiber p (InfinityCat.NFin.pt n) ⟶ fiber p (InfinityCat.NFin.pt 1)),
      (∀ i, AmbiBCSanity.IsTransport p (InfinityCat.NFin.rho n i) (F i)) ∧
        InfinityCat.IsEquivalence (Pi.lift F) := by
  obtain ⟨F, hF, hE⟩ := InfinityCat.IsSymmetricMonoidal.segal (p := p) n
  refine ⟨fun i => (AmbiBCSanity.fiberIsoFibre p _).hom ≫ F i ≫
    (AmbiBCSanity.fiberIsoFibre p _).inv,
    fun i => AmbiBCSanity.isTransport_of_isAssociatedFunctor (hF i), ?_⟩
  have e : (Pi.lift fun i => (AmbiBCSanity.fiberIsoFibre p _).hom ≫ F i ≫
      (AmbiBCSanity.fiberIsoFibre p _).inv) =
      (AmbiBCSanity.fiberIsoFibre p (InfinityCat.NFin.pt n)).hom ≫ Pi.lift F ≫
        (Pi.mapIso fun _ : Fin n =>
          (AmbiBCSanity.fiberIsoFibre p (InfinityCat.NFin.pt 1)).symm).hom := by
    refine Pi.hom_ext _ _ fun i => ?_
    simp
  rw [e]
  exact hE.iso_comp_iso _ _

section SymmetricMonoidalModels

open InfinityCat InfinityCat.SymmetricMonoidalSanity

/-- The symmetric monoidal ∞-category of a commutative monoid `M`: the nerve of the category of
elements of `⟨n⟩ ↦ Mⁿ`, over the nerve of pointed finite sets. -/
abbrev AmbiBCSanity.monoidProj (M : Type u) [CommMonoid M] :
    nerve (monoidFunctor M).Elements ⟶ NFin.{u} :=
  nerveMap (CategoryOfElements.π (monoidFunctor M))

/-- The simplices of the fiber over `⟨n⟩` of the ∞-category of a commutative monoid `M`, in
every dimension, are the `n`-tuples of elements of `M`. -/
noncomputable def AmbiBCSanity.fiberMonoidEquiv (M : Type u) [CommMonoid M] (n : ℕ)
    (Δ : SimplexCategoryᵒᵖ) :
    (fiber (AmbiBCSanity.monoidProj M) (NFin.pt n)).obj Δ ≃ (Fin n → M) :=
  ((AmbiBCSanity.fiberIsoFibre (AmbiBCSanity.monoidProj M) (NFin.pt n)).app Δ).toEquiv.trans
    (fibreElementsEquiv (monoidFunctor M) (FinPtd.of n) Δ)

/-- The simplex of the fiber over `⟨n⟩` attached to a tuple `x` is the degenerate simplex at the
object `(⟨n⟩, x)` of the category of elements. -/
theorem fst_fiberMonoidEquiv_symm (M : Type u) [CommMonoid M] (n : ℕ)
    (Δ : SimplexCategoryᵒᵖ) (x : Fin n → M) :
    (pullback.fst (AmbiBCSanity.monoidProj M) (const (NFin.pt n))).app Δ
      ((AmbiBCSanity.fiberMonoidEquiv M n Δ).symm x) =
      (nerve (monoidFunctor M).Elements).map (Δ.unop.const ⦋0⦌ 0).op
        (nerveEquiv.symm ((monoidFunctor M).elementsMk (FinPtd.of n) x)) := by
  have h := congrArg
    (fun φ => φ.app Δ ((fibreElementsEquiv (monoidFunctor M) (FinPtd.of n) Δ).symm x))
    (AmbiBCSanity.fiberIsoFibre_inv_fst (AmbiBCSanity.monoidProj M) (NFin.pt n))
  exact h.trans (fibreElementsEquiv_symm_val _ _ _ _)

/-- The tuple attached to a simplex of the fiber does not change under simplicial operators. -/
lemma AmbiBCSanity.fiberMonoidEquiv_map (M : Type u) [CommMonoid M] (n : ℕ)
    {Δ Δ' : SimplexCategoryᵒᵖ} (φ : Δ ⟶ Δ')
    (s : (fiber (AmbiBCSanity.monoidProj M) (NFin.pt n)).obj Δ) :
    AmbiBCSanity.fiberMonoidEquiv M n Δ'
      ((fiber (AmbiBCSanity.monoidProj M) (NFin.pt n)).map φ s) =
      AmbiBCSanity.fiberMonoidEquiv M n Δ s := by
  have hn := NatTrans.naturality_apply
    (AmbiBCSanity.fiberIsoFibre (AmbiBCSanity.monoidProj M) (NFin.pt n)).hom φ s
  change fibreElementsEquiv _ _ Δ' ((AmbiBCSanity.fiberIsoFibre (AmbiBCSanity.monoidProj M)
    (NFin.pt n)).hom.app Δ' ((fiber (AmbiBCSanity.monoidProj M) (NFin.pt n)).map φ s)) =
      fibreElementsEquiv _ _ Δ ((AmbiBCSanity.fiberIsoFibre (AmbiBCSanity.monoidProj M)
        (NFin.pt n)).hom.app Δ s)
  rw [hn]
  exact fibreElementsEquiv_map _ _ φ _

/-- The fiber over `⟨n⟩` of the symmetric monoidal ∞-category of a commutative monoid `M` is the
discrete simplicial set on `Mⁿ`. -/
theorem fiber_monoid_iso (M : Type u) [CommMonoid M] (n : ℕ) :
    Nonempty (fiber (AmbiBCSanity.monoidProj M) (NFin.pt n) ≅
      (Functor.const SimplexCategoryᵒᵖ).obj (Fin n → M)) :=
  ⟨NatIso.ofComponents (fun Δ => (AmbiBCSanity.fiberMonoidEquiv M n Δ).toIso) (fun φ => by
    ext s
    exact AmbiBCSanity.fiberMonoidEquiv_map M n φ s)⟩

/-- For the monoid `ZMod 2` under multiplication, the fiber over `⟨n⟩` has `2 ^ n` objects. -/
theorem card_fiber_monoid_zmod_two (n : ℕ) :
    Nat.card ((fiber (AmbiBCSanity.monoidProj (ZMod 2)) (NFin.pt n)) _⦋0⦌) = 2 ^ n := by
  rw [Nat.card_congr (AmbiBCSanity.fiberMonoidEquiv (ZMod 2) n _)]
  simp

/-- In the ∞-category of a commutative monoid `M`, the transport along the edge of a pointed map
`f : ⟨m⟩ ⟶ ⟨n⟩` exists, is unique, and is the map `Mᵐ ⟶ Mⁿ` that multiplies the entries over
each point of `⟨n⟩`. -/
theorem isTransport_monoid_iff (M : Type u) [CommMonoid M] {m n : ℕ}
    (f : FinPtd.of.{u} m ⟶ FinPtd.of n)
    (T : fiber (AmbiBCSanity.monoidProj M) (NFin.pt m) ⟶
      fiber (AmbiBCSanity.monoidProj M) (NFin.pt n)) :
    AmbiBCSanity.IsTransport (AmbiBCSanity.monoidProj M) (nerve.edgeMk f) T ↔
      ∀ (Δ : SimplexCategoryᵒᵖ) (x : Fin m → M), AmbiBCSanity.fiberMonoidEquiv M n Δ
        (T.app Δ ((AmbiBCSanity.fiberMonoidEquiv M m Δ).symm x)) = (monoidFunctor M).map f x := by
  have key : ∀ (Δ : SimplexCategoryᵒᵖ) (x : Fin m → M),
      fibreElementsEquiv (monoidFunctor M) (FinPtd.of n) Δ
        ((fibreElementsMap (monoidFunctor M) f).app Δ
          ((fibreElementsEquiv (monoidFunctor M) (FinPtd.of m) Δ).symm x)) =
        (monoidFunctor M).map f x := fun Δ x =>
    (congrArg (fibreElementsEquiv (monoidFunctor M) (FinPtd.of n) Δ)
      (fibreElementsMap_app_symm (monoidFunctor M) f Δ x)).trans (Equiv.apply_symm_apply _ _)
  constructor
  · intro hT Δ x
    have h := (AmbiBCSanity.isAssociatedFunctor_of_isTransport hT).eq_fibreElementsMap
      (F := monoidFunctor M)
    refine Eq.trans ?_ (key Δ x)
    rw [← h]
    rfl
  · intro hT
    have h : (AmbiBCSanity.fiberIsoFibre (AmbiBCSanity.monoidProj M) (NFin.pt m)).inv ≫ T ≫
        (AmbiBCSanity.fiberIsoFibre (AmbiBCSanity.monoidProj M) (NFin.pt n)).hom =
        fibreElementsMap (monoidFunctor M) f := by
      ext Δ y
      obtain ⟨x, rfl⟩ := (fibreElementsEquiv (monoidFunctor M) (FinPtd.of m) Δ).symm.surjective y
      apply (fibreElementsEquiv (monoidFunctor M) (FinPtd.of n) Δ).injective
      exact (hT Δ x).trans (key Δ x).symm
    have hT' : T = (AmbiBCSanity.fiberIsoFibre (AmbiBCSanity.monoidProj M) (NFin.pt m)).hom ≫
        fibreElementsMap (monoidFunctor M) f ≫
          (AmbiBCSanity.fiberIsoFibre (AmbiBCSanity.monoidProj M) (NFin.pt n)).inv :=
      (AmbiBCSanity.eq_conj_conj _ _ T).trans (congrArg (fun G =>
        (AmbiBCSanity.fiberIsoFibre (AmbiBCSanity.monoidProj M) (NFin.pt m)).hom ≫ G ≫
          (AmbiBCSanity.fiberIsoFibre (AmbiBCSanity.monoidProj M) (NFin.pt n)).inv) h)
    exact hT' ▸ AmbiBCSanity.isTransport_of_isAssociatedFunctor
      (isAssociatedFunctor_fibreElementsMap (monoidFunctor M) f)

/-- In the ∞-category of a commutative monoid, the transport along `ρⁱ : ⟨n⟩ ⟶ ⟨1⟩` is the
`i`-th coordinate `Mⁿ ⟶ M`: the splitting of the fiber over `⟨n⟩` is the identification of
`Mⁿ` with the `n`-fold product of `M`. -/
theorem isTransport_rho_monoid_iff (M : Type u) [CommMonoid M] (n : ℕ) (i : Fin n)
    (T : fiber (AmbiBCSanity.monoidProj M) (NFin.pt n) ⟶
      fiber (AmbiBCSanity.monoidProj M) (NFin.pt 1)) :
    AmbiBCSanity.IsTransport (AmbiBCSanity.monoidProj M) (NFin.rho n i) T ↔
      ∀ (Δ : SimplexCategoryᵒᵖ) (x : Fin n → M), AmbiBCSanity.fiberMonoidEquiv M 1 Δ
        (T.app Δ ((AmbiBCSanity.fiberMonoidEquiv M n Δ).symm x)) = fun _ => x i := by
  refine (isTransport_monoid_iff M (FinPtd.rho n i) T).trans (forall₂_congr fun Δ x => ?_)
  rw [show (monoidFunctor M).map (FinPtd.rho n i) x = fun _ => x i from
    funext fun j => monoidFunctor_map_rho M n i x j]

/-- In the ∞-category of a commutative monoid, the tensor functor of the fold map
`⟨2⟩ ⟶ ⟨1⟩` is the multiplication `M² ⟶ M`. -/
theorem isTransport_fold_monoid_iff (M : Type u) [CommMonoid M]
    (T : fiber (AmbiBCSanity.monoidProj M) (NFin.pt 2) ⟶
      fiber (AmbiBCSanity.monoidProj M) (NFin.pt 1)) :
    AmbiBCSanity.IsTransport (AmbiBCSanity.monoidProj M) (NFin.fold 2) T ↔
      ∀ (Δ : SimplexCategoryᵒᵖ) (x : Fin 2 → M), AmbiBCSanity.fiberMonoidEquiv M 1 Δ
        (T.app Δ ((AmbiBCSanity.fiberMonoidEquiv M 2 Δ).symm x)) = fun _ => x 0 * x 1 := by
  refine (isTransport_monoid_iff M (FinPtd.fold 2) T).trans (forall₂_congr fun Δ x => ?_)
  rw [show (monoidFunctor M).map (FinPtd.fold 2) x = fun _ => x 0 * x 1 from
    funext fun j => monoidFunctor_map_fold_two M x j]

/-- The fiber over `⟨n⟩` of the symmetric monoidal ∞-category of truth values is the nerve of
the families of `n` propositions ordered by implication. -/
noncomputable def AmbiBCSanity.fiberTruthValuesIso (n : ℕ) :
    fiber PropFam.proj.{u} (NFin.pt n) ≅ nerve (PropFam.Fibre.{u} n) :=
  AmbiBCSanity.fiberIsoFibre PropFam.proj.{u} (NFin.pt n) ≪≫ (PropFam.fibreIso n).symm

/-- The identification of the nerve of the families of `n` propositions with the fiber over
`⟨n⟩` is the nerve of the inclusion of these families in all finite families. -/
theorem fiberTruthValuesIso_inv_fst (n : ℕ) :
    (AmbiBCSanity.fiberTruthValuesIso.{u} n).inv ≫
        pullback.fst PropFam.proj.{u} (const (NFin.pt n)) =
      nerveMap (PropFam.fibreIncl n) := by
  change ((PropFam.fibreIso n).hom ≫
    (AmbiBCSanity.fiberIsoFibre PropFam.proj.{u} (NFin.pt n)).inv) ≫
      pullback.fst PropFam.proj.{u} (const (NFin.pt n)) = _
  rw [Category.assoc, AmbiBCSanity.fiberIsoFibre_inv_fst]
  exact PropFam.fibreIso_hom_ι n

/-- A fiber that is not discrete: over `⟨n⟩`, the fiber of the ∞-category of truth values is
the nerve of the families of `n` propositions ordered by implication. -/
theorem fiber_truthValues_iso (n : ℕ) :
    Nonempty (fiber PropFam.proj.{u} (NFin.pt n) ≅ nerve (PropFam.Fibre.{u} n)) :=
  ⟨AmbiBCSanity.fiberTruthValuesIso n⟩

/-- In the ∞-category of truth values, the transport along the edge of a pointed map `α` exists,
is unique, and is the nerve of the functor taking a family to its disjunctions over the fibres
of `α`. -/
theorem isTransport_truthValues_iff {m k : ℕ} (α : FinPtd.of.{u} m ⟶ FinPtd.of k)
    (T : fiber PropFam.proj.{u} (NFin.pt m) ⟶ fiber PropFam.proj.{u} (NFin.pt k)) :
    AmbiBCSanity.IsTransport PropFam.proj.{u} (nerve.edgeMk α) T ↔
      T = (AmbiBCSanity.fiberTruthValuesIso m).hom ≫ nerveMap (PropFam.pushFunctor α) ≫
        (AmbiBCSanity.fiberTruthValuesIso k).inv := by
  have e : (AmbiBCSanity.fiberTruthValuesIso.{u} m).hom ≫ nerveMap (PropFam.pushFunctor α) ≫
      (AmbiBCSanity.fiberTruthValuesIso k).inv =
      (AmbiBCSanity.fiberIsoFibre PropFam.proj.{u} (NFin.pt m)).hom ≫ PropFam.pushMap α ≫
        (AmbiBCSanity.fiberIsoFibre PropFam.proj.{u} (NFin.pt k)).inv := by
    simp [AmbiBCSanity.fiberTruthValuesIso, PropFam.pushMap]
  rw [e]
  constructor
  · intro hT
    have h := (PropFam.isAssociatedFunctor_iff α _).1
      (AmbiBCSanity.isAssociatedFunctor_of_isTransport hT)
    exact (AmbiBCSanity.eq_conj_conj _ _ T).trans (congrArg (fun G =>
      (AmbiBCSanity.fiberIsoFibre PropFam.proj.{u} (NFin.pt m)).hom ≫ G ≫
        (AmbiBCSanity.fiberIsoFibre PropFam.proj.{u} (NFin.pt k)).inv) h)
  · intro hT
    exact hT ▸ AmbiBCSanity.isTransport_of_isAssociatedFunctor
      (PropFam.isAssociatedFunctor_pushMap α)

/-- The splitting for the ∞-category of a commutative monoid: the coordinates exhibit the fiber
over `⟨n⟩` as the `n`-fold product of the fiber over `⟨1⟩`. -/
theorem exists_isTransport_rho_isEquivalence_monoid (M : Type u) [CommMonoid M] (n : ℕ) :
    ∃ F : Fin n → (fiber (AmbiBCSanity.monoidProj M) (NFin.pt n) ⟶
        fiber (AmbiBCSanity.monoidProj M) (NFin.pt 1)),
      (∀ i, AmbiBCSanity.IsTransport (AmbiBCSanity.monoidProj M) (NFin.rho n i) (F i)) ∧
        InfinityCat.IsEquivalence (Pi.lift F) :=
  haveI := isSymmetricMonoidal_monoid M
  exists_isTransport_rho_isEquivalence _ n

/-- The splitting for the ∞-category of truth values, whose fibers are not discrete. -/
theorem exists_isTransport_rho_isEquivalence_truthValues (n : ℕ) :
    ∃ F : Fin n → (fiber PropFam.proj.{u} (NFin.pt n) ⟶ fiber PropFam.proj.{u} (NFin.pt 1)),
      (∀ i, AmbiBCSanity.IsTransport PropFam.proj.{u} (NFin.rho n i) (F i)) ∧
        InfinityCat.IsEquivalence (Pi.lift F) :=
  exists_isTransport_rho_isEquivalence _ n

end SymmetricMonoidalModels

/-- Every edge is coCartesian for the identity map: lifts are the given simplices of the base. -/
theorem isCocartesianEdge_id (X : SSet.{u}) (e : X _⦋1⦌) : IsCocartesianEdge (𝟙 X) e := by
  intro n σ τ _ sq
  exact ⟨⟨{ l := τ, fac_left := by simpa only [Category.comp_id] using sq.w.symm }⟩⟩

/-- Every edge is Cartesian for the identity map: lifts are the given simplices of the base. -/
theorem isCartesianEdge_id (X : SSet.{u}) (e : X _⦋1⦌) : IsCartesianEdge (𝟙 X) e := by
  intro n σ τ _ sq
  exact ⟨⟨{ l := τ, fac_left := by simpa only [Category.comp_id] using sq.w.symm }⟩⟩

/-- The transport edge of `f_!` at a vertex `c` of `C_x` is a `q`-coCartesian lift of `f`. -/
theorem FiberAdjunction.push_transport {q : C ⟶ X} [InnerFibration q] {x y : X _⦋0⦌}
    {f : Edge x y} (A : FiberAdjunction q f) (c : (fiber q x) _⦋0⦌) :
    q.app _ (yonedaEquiv (lift (const c) (𝟙 Δ[1]) ≫ A.pushHomotopy)) = f.edge ∧
      IsCocartesianEdge q (yonedaEquiv (lift (const c) (𝟙 Δ[1]) ≫ A.pushHomotopy)) := by
  refine ⟨?_, A.pushHomotopy_cocartesian c⟩
  rw [← yonedaEquiv_comp, Category.assoc, A.pushHomotopy_over, ← Category.assoc, lift_snd,
    Category.id_comp, Equiv.apply_symm_apply]

/-- The transport edge of `f^*` at a vertex `d` of `C_y` is a `q`-Cartesian lift of `f`. -/
theorem FiberAdjunction.pull_transport {q : C ⟶ X} [InnerFibration q] {x y : X _⦋0⦌}
    {f : Edge x y} (A : FiberAdjunction q f) (d : (fiber q y) _⦋0⦌) :
    q.app _ (yonedaEquiv (lift (const d) (𝟙 Δ[1]) ≫ A.pullHomotopy)) = f.edge ∧
      IsCartesianEdge q (yonedaEquiv (lift (const d) (𝟙 Δ[1]) ≫ A.pullHomotopy)) := by
  refine ⟨?_, A.pullHomotopy_cartesian d⟩
  rw [← yonedaEquiv_comp, Category.assoc, A.pullHomotopy_over, ← Category.assoc, lift_snd,
    Category.id_comp, Equiv.apply_symm_apply]

/-- The `j`-th vertex of the image of a simplex under a map into a standard simplex. -/
lemma AmbiBCSanity.app_apply_eq {K : SSet.{u}} {m k : ℕ} (f : K ⟶ Δ[m]) (x : K _⦋k⦌)
    (j : Fin (k + 1)) :
    f.app _ x j = f.app _ (K.map (SimplexCategory.const ⦋0⦌ ⦋k⦌ j).op x) 0 := by
  rw [NatTrans.naturality_apply]
  rfl

open AmbiBCSanity

/-- A map into a standard simplex is determined by its values on vertices. -/
lemma AmbiBCSanity.stdSimplex_hom_ext {K : SSet.{u}} {m : ℕ} {f g : K ⟶ Δ[m]}
    (h : ∀ v : K _⦋0⦌, f.app _ v = g.app _ v) : f = g := by
  ext ⟨k⟩ x
  induction k using SimplexCategory.rec with | _ k => ?_
  apply SSet.stdSimplex.ext
  intro j
  change f.app _ x j = g.app _ x j
  rw [app_apply_eq f, app_apply_eq g, h]

/-- The edge `0 ⟶ 1` of `Δ[1]` is not coCartesian over `Δ[0]`. -/
theorem not_isCocartesianEdge_stdSimplex_one :
    ¬ IsCocartesianEdge (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}))
      (SSet.stdSimplex.edge 1 0 1 (Fin.zero_le _)) := by
  intro h
  have hw : SSet.stdSimplex.{u}.δ (1 : Fin 2) ≫
      yonedaEquiv.symm (SSet.stdSimplex.edge.{u} 1 0 1 (by decide)) =
      SSet.stdSimplex.{u}.δ 1 ≫ yonedaEquiv.symm (SSet.stdSimplex.edge.{u} 1 0 0 le_rfl) := by
    rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, SSet.stdSimplex.δ_comp_yonedaEquiv_symm]
    exact congrArg _ (by decide)
  have he : horn.edge.{u} 2 0 0 1 (Fin.zero_le _) (by decide) = yonedaEquiv horn₂₀.ι₀₁ :=
    Subtype.ext (SSet.stdSimplex.ext _ _ (by decide))
  obtain ⟨⟨l, hl, -⟩⟩ := h 0 (horn₂₀.isPushout.desc _ _ hw) (SSet.stdSimplex.isTerminalObj₀.from _)
    (by rw [he, ← yonedaEquiv_comp, horn₂₀.isPushout.inl_desc, Equiv.apply_symm_apply])
    ⟨SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  obtain ⟨s, rfl⟩ := yonedaEquiv.symm.surjective l
  have h₁ := horn₂₀.isPushout.inl_desc _ _ hw
  have h₂ := horn₂₀.isPushout.inr_desc _ _ hw
  rw [← hl, ← Category.assoc, horn.ι_ι, SSet.stdSimplex.δ_comp_yonedaEquiv_symm] at h₁ h₂
  have a₁ := congr_arg (fun t => t 1) (yonedaEquiv.symm.injective h₁)
  have a₂ := congr_arg (fun t => t 1) (yonedaEquiv.symm.injective h₂)
  change s 1 = 1 at a₁
  change s 2 = 0 at a₂
  have := SSet.stdSimplex.monotone_apply s (show (1 : Fin 3) ≤ 2 by decide)
  simp only [a₁, a₂] at this
  exact absurd this (by decide)

/-- The edge `0 ⟶ 1` of `Δ[1]` is not Cartesian over `Δ[0]`. -/
theorem not_isCartesianEdge_stdSimplex_one :
    ¬ IsCartesianEdge (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}))
      (SSet.stdSimplex.edge 1 0 1 (Fin.zero_le _)) := by
  intro h
  have hw : SSet.stdSimplex.{u}.δ (0 : Fin 2) ≫
        yonedaEquiv.symm (SSet.stdSimplex.edge.{u} 1 1 1 le_rfl) =
      SSet.stdSimplex.{u}.δ 0 ≫ yonedaEquiv.symm (SSet.stdSimplex.edge.{u} 1 0 1 (by decide)) := by
    rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, SSet.stdSimplex.δ_comp_yonedaEquiv_symm]
    exact congrArg _ (by decide)
  have he : ∀ x, x = yonedaEquiv horn₂₂.ι₁₂ →
      (horn₂₂.isPushout.desc _ _ hw).app _ x = SSet.stdSimplex.edge 1 0 1 (Fin.zero_le _) := by
    rintro _ rfl
    rw [← yonedaEquiv_comp, horn₂₂.isPushout.inr_desc, Equiv.apply_symm_apply]
  obtain ⟨⟨l, hl, -⟩⟩ := h 0 (horn₂₂.isPushout.desc _ _ hw) (SSet.stdSimplex.isTerminalObj₀.from _)
    (he _ (Subtype.ext (SSet.stdSimplex.ext _ _ (by decide))))
    ⟨SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  obtain ⟨s, rfl⟩ := yonedaEquiv.symm.surjective l
  have h₁ := horn₂₂.isPushout.inl_desc _ _ hw
  have h₂ := horn₂₂.isPushout.inr_desc _ _ hw
  rw [← hl, ← Category.assoc] at h₁ h₂
  erw [horn.ι_ι] at h₁ h₂
  rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm] at h₁ h₂
  have a₁ := congr_arg (fun t => t 0) (yonedaEquiv.symm.injective h₁)
  have a₂ := congr_arg (fun t => t 0) (yonedaEquiv.symm.injective h₂)
  change s 0 = 1 at a₁
  change s 1 = 0 at a₂
  have := SSet.stdSimplex.monotone_apply s (show (0 : Fin 3) ≤ 1 by decide)
  simp only [a₁, a₂] at this
  exact absurd this (by decide)

/-- The projection `Δ[2] ⟶ Δ[1]` with vertices `0 ↦ 0`, `1 ↦ 1`, `2 ↦ 1` (helper for the
separating example). -/
noncomputable abbrev collapse₁₂ : (Δ[2] : SSet.{u}) ⟶ Δ[1] :=
  yonedaEquiv.symm (SSet.stdSimplex.triangle 0 1 1 (by decide) (by decide))

/-- Separating example: over `collapse₁₂ : Δ[2] ⟶ Δ[1]`, the edge `0 ⟶ 2` is not coCartesian (the
left horn `(0 ⟶ 2, 0 ⟶ 1)` over `0 ⟶ 1 ⟶ 1` would need an edge `2 ⟶ 1`). -/
theorem not_isCocartesianEdge_collapse₁₂ :
    ¬ IsCocartesianEdge collapse₁₂.{u} (SSet.stdSimplex.edge 2 0 2 (by decide)) := by
  intro h
  have hw : SSet.stdSimplex.{u}.δ (1 : Fin 2) ≫
      yonedaEquiv.symm (SSet.stdSimplex.edge.{u} 2 0 2 (by decide)) =
      SSet.stdSimplex.{u}.δ 1 ≫ yonedaEquiv.symm (SSet.stdSimplex.edge.{u} 2 0 1 (by decide)) := by
    rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, SSet.stdSimplex.δ_comp_yonedaEquiv_symm]
    exact congrArg _ (by decide)
  have he : horn.edge.{u} 2 0 0 1 (Fin.zero_le _) (by decide) = yonedaEquiv horn₂₀.ι₀₁ :=
    Subtype.ext (SSet.stdSimplex.ext _ _ (by decide))
  have hsq : CommSq (horn₂₀.isPushout.desc _ _ hw) Λ[2, 0].ι collapse₁₂
      (yonedaEquiv.symm (SSet.stdSimplex.triangle 0 1 1 (by decide) (by decide))) := ⟨by
    apply horn₂₀.isPushout.hom_ext
    · rw [horn₂₀.isPushout.inl_desc_assoc, ← Category.assoc, horn.ι_ι,
        SSet.stdSimplex.δ_comp_yonedaEquiv_symm, yonedaEquiv_symm_comp]
      exact congrArg _ (SSet.stdSimplex.ext _ _ (by decide))
    · rw [horn₂₀.isPushout.inr_desc_assoc, ← Category.assoc, horn.ι_ι,
        SSet.stdSimplex.δ_comp_yonedaEquiv_symm, yonedaEquiv_symm_comp]
      exact congrArg _ (SSet.stdSimplex.ext _ _ (by decide))⟩
  obtain ⟨⟨l, hl, -⟩⟩ := h 0 (horn₂₀.isPushout.desc _ _ hw) _
    (by rw [he, ← yonedaEquiv_comp, horn₂₀.isPushout.inl_desc, Equiv.apply_symm_apply]) hsq
  obtain ⟨s, rfl⟩ := yonedaEquiv.symm.surjective l
  have h₁ := horn₂₀.isPushout.inl_desc _ _ hw
  have h₂ := horn₂₀.isPushout.inr_desc _ _ hw
  rw [← hl, ← Category.assoc, horn.ι_ι, SSet.stdSimplex.δ_comp_yonedaEquiv_symm] at h₁ h₂
  have a₁ := congr_arg (fun t => t 1) (yonedaEquiv.symm.injective h₁)
  have a₂ := congr_arg (fun t => t 1) (yonedaEquiv.symm.injective h₂)
  change s 1 = 2 at a₁
  change s 2 = 1 at a₂
  have := SSet.stdSimplex.monotone_apply s (show (1 : Fin 3) ≤ 2 by decide)
  simp only [a₁, a₂] at this
  exact absurd this (by decide)

/-- A vertex of a horn of dimension at least 2 is the constant simplex at its value. -/
lemma AmbiBCSanity.horn_vertex_eq {n : ℕ} {i : Fin (n + 3)} (w : (Λ[n + 2, i] : SSet.{u}) _⦋0⦌) :
    w = horn.const n i (w.val 0) (op ⦋0⦌) :=
  Subtype.ext (SSet.stdSimplex.ext _ _ fun k => by fin_cases k; rfl)

/-- Separating example: over `collapse₁₂ : Δ[2] ⟶ Δ[1]`, the edge `0 ⟶ 2` is Cartesian. Every
right horn into `Δ[2]` with last edge `0 ⟶ 2` lying over a simplex of `Δ[1]` has monotone
vertices, and the simplex with those vertices fills it. -/
theorem isCartesianEdge_collapse₁₂ :
    IsCartesianEdge collapse₁₂.{u} (SSet.stdSimplex.edge 2 0 2 (by decide)) := by
  intro n σ τ he sq
  obtain ⟨t, rfl⟩ := yonedaEquiv.symm.surjective τ
  let v : Fin (n + 3) → Fin 3 := fun j => σ.app _ (horn.const n (Fin.last (n + 2)) j (op ⦋0⦌)) 0
  have hτ : ∀ j, t j =
      SSet.stdSimplex.triangle.{u} (n := 1) 0 1 1 (by decide) (by decide) (v j) := by
    intro j
    have key : (σ ≫ collapse₁₂).app _ (horn.const n (Fin.last (n + 2)) j (op ⦋0⦌)) =
        (Λ[n + 2, Fin.last (n + 2)].ι ≫ yonedaEquiv.symm t).app _
          (horn.const n (Fin.last (n + 2)) j (op ⦋0⦌)) := by
      rw [sq.w]
    exact (congr_arg (fun x => x 0) key).symm
  have hmono : Monotone v := by
    intro j j' hjj'
    by_cases H : ({Fin.last (n + 2), j, j'} : Finset (Fin (n + 3))).card ≤ n + 2
    · have e₀ : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op
          (horn.edge (n + 2) (Fin.last (n + 2)) j j' hjj' H) =
            horn.const n (Fin.last (n + 2)) j (op ⦋0⦌) :=
        Subtype.ext (SSet.stdSimplex.ext _ _ fun k => by fin_cases k; rfl)
      have e₁ : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op
          (horn.edge (n + 2) (Fin.last (n + 2)) j j' hjj' H) =
            horn.const n (Fin.last (n + 2)) j' (op ⦋0⦌) :=
        Subtype.ext (SSet.stdSimplex.ext _ _ fun k => by fin_cases k; rfl)
      have := SSet.stdSimplex.monotone_apply
        (σ.app _ (horn.edge (n + 2) (Fin.last (n + 2)) j j' hjj' H))
        (show (0 : Fin 2) ≤ 1 by decide)
      change σ.app (op ⦋1⦌) (horn.edge (n + 2) (Fin.last (n + 2)) j j' hjj' H) 0 ≤
        σ.app (op ⦋1⦌) (horn.edge (n + 2) (Fin.last (n + 2)) j j' hjj' H) 1 at this
      rwa [app_apply_eq σ _ 0, app_apply_eq σ _ 1, e₀, e₁] at this
    · have hc : ({Fin.last (n + 2), j, j'} : Finset (Fin (n + 3))).card ≤ 3 :=
        Finset.card_le_three
      obtain rfl : n = 0 := by omega
      have hj : j = 0 ∧ j' = 1 := by
        revert H hjj'
        revert j j'
        decide
      obtain ⟨rfl, rfl⟩ := hj
      have e₁ : (Λ[0 + 2, Fin.last (0 + 2)] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op
          (horn.edge (0 + 2) (Fin.last (0 + 2)) (Fin.last (0 + 1)).castSucc (Fin.last (0 + 2))
            (Fin.le_last _) (by decide)) =
            horn.const 0 (Fin.last (0 + 2)) 1 (op ⦋0⦌) :=
        Subtype.ext (SSet.stdSimplex.ext _ _ fun k => by fin_cases k; rfl)
      have hv₁ : v 1 = 0 := by
        have := congr_arg (fun x : (Δ[2] : SSet.{u}) _⦋1⦌ => x 0) he
        change σ.app (op ⦋1⦌) _ 0 = 0 at this
        rwa [app_apply_eq σ _ 0, e₁] at this
      have h₀₁ := SSet.stdSimplex.monotone_apply t (show (0 : Fin 3) ≤ 1 by decide)
      change t 0 ≤ t 1 at h₀₁
      rw [hτ 0, hτ 1, hv₁] at h₀₁
      change v 0 ≤ v 1
      rw [hv₁]
      revert h₀₁
      generalize v 0 = a
      revert a
      decide
  let s : (Δ[2] : SSet.{u}) _⦋n + 2⦌ :=
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨v, hmono⟩)
  refine ⟨⟨{ l := yonedaEquiv.symm s, fac_left := ?_, fac_right := ?_ }⟩⟩
  · refine stdSimplex_hom_ext fun w => SSet.stdSimplex.ext _ _ fun k => ?_
    fin_cases k
    conv_rhs => rw [horn_vertex_eq w]
    rfl
  · refine stdSimplex_hom_ext fun w => SSet.stdSimplex.ext _ _ fun k => ?_
    fin_cases k
    exact (hτ (w 0)).symm

/-- The identity of any simplicial set satisfies the Beck–Chevalley condition for every class of
squares: all edges are (co)Cartesian and every comparison edge `v` is degenerate. -/
theorem isBeckChevalleyFibrationFor_id (X : SSet.{u}) :
    ∀ squares, IsBeckChevalleyFibrationFor (𝟙 X) squares := by
  intro squares
  refine ⟨inferInstance, fun c s hs => ⟨s, hs, rfl, isCartesianEdge_id X s⟩,
    fun c s hs => ⟨s, hs, rfl, isCocartesianEdge_id X s⟩, ?_⟩
  intro x'' x y'' y f'' g g'' f h τ₁ τ₂ _ c'' c d e e' a b' a' b v w k T₁ T₂ T₃ _ _ _ _ _ _ h₃
  have h₃' : T₃.simplex = X.σ 1 f''.edge := h₃
  have hv : v.edge = (Edge.id y'').edge := by
    rw [← T₃.d₀, h₃']
    exact (Edge.CompStruct.compId f'').d₀
  have he : e = y'' := by
    rw [← v.src_eq, hv]
    exact (Edge.id y'').src_eq
  have he' : e' = y'' := by
    rw [← v.tgt_eq, hv]
    exact (Edge.id y'').tgt_eq
  subst he he'
  obtain rfl := Edge.ext hv
  exact ⟨Edge.InvStruct.invStructId _⟩

/-- The identity of any simplicial set is a Beck–Chevalley fibration: the condition holds on
every pullback square of `X`. -/
theorem isBeckChevalleyFibration_id (X : SSet.{u}) : IsBeckChevalleyFibration (𝟙 X) :=
  isBeckChevalleyFibrationFor_id X _

/-- The vertex `0 : Δ[0] ⟶ Δ[1]` satisfies the Beck–Chevalley condition for no class of squares:
the edge `0 ⟶ 1` has no coCartesian lift starting at the point. -/
theorem not_isBeckChevalleyFibrationFor_vertex
    (squares : ∀ ⦃x'' x y'' y : (Δ[1] : SSet.{u}) _⦋0⦌⦄ ⦃f'' : Edge x'' y''⦄ ⦃g : Edge y'' y⦄
      ⦃g'' : Edge x'' x⦄ ⦃f : Edge x y⦄ ⦃h : Edge x'' y⦄,
      Edge.CompStruct f'' g h → Edge.CompStruct g'' f h → Prop) :
    ¬ IsBeckChevalleyFibrationFor
      (const (SSet.stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) squares := by
  rintro ⟨-, -, hco, -⟩
  obtain ⟨e, -, he, -⟩ := hco (SSet.stdSimplex.obj₀Equiv.symm 0)
    (SSet.stdSimplex.edge 1 0 1 (by decide)) (by decide)
  have key : (Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
      (SSet.stdSimplex.obj₀Equiv.symm 0) ≠ SSet.stdSimplex.edge 1 0 1 (by decide) := by decide
  exact key he

/-- The vertex `0 : Δ[0] ⟶ Δ[1]` is not a Beck–Chevalley fibration. -/
theorem not_isBeckChevalleyFibration_vertex :
    ¬ IsBeckChevalleyFibration
      (const (SSet.stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) :=
  not_isBeckChevalleyFibrationFor_vertex _

/-- Cone spaces in a terminal simplicial set are terminal. -/
noncomputable def AmbiBCSanity.isTerminalConeSpace' {X : SSet.{u}} (hX : IsTerminal X)
    {K : SSet.{u}} (p : K ⟶ X) : IsTerminal (coneSpace p) :=
  isTerminalPullback _ _ (isTerminalIhom (isTerminalIhom hX _) _) hX
    (isTerminalIhom (isTerminalIhom hX _) _) (isTerminalIhom (isTerminalIhom hX _) _)

/-- Every vertex of a terminal simplicial set is terminal (dual of
`isHomInitial_of_isTerminal`). -/
theorem AmbiBCSanity.isHomTerminal_of_isTerminal {X : SSet.{u}} (hX : IsTerminal X) (v : X _⦋0⦌) :
    IsHomTerminal X v :=
  fun w => trivialFibrations_toUnit_of_isTerminal (isTerminalHomSpace hX w v)

/-- Degenerate case: the square of `Δ[0]` is a pullback square, since the cone space over any
diagram in `Δ[0]` is terminal. -/
theorem isPullbackSquare_stdSimplex_zero (v : (Δ[0] : SSet.{u}) _⦋0⦌) :
    IsPullbackSquare (Edge.CompStruct.idCompId v) (Edge.CompStruct.idCompId v) := by
  have : Subsingleton ((Δ[0] : SSet.{u}) _⦋2⦌) := SSet.stdSimplex.objEquiv.subsingleton
  exact ⟨vertexOfIsTerminal (isTerminalConeSpace' SSet.stdSimplex.isTerminalObj₀ _),
    Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _,
    isHomTerminal_of_isTerminal (isTerminalConeSpace' SSet.stdSimplex.isTerminalObj₀ _) _⟩

/-- The legs of a cone at the vertex `e(0)` of the diagram, read at the apex end. -/
noncomputable def AmbiBCSanity.legStart {K X : SSet.{u}} (p : K ⟶ X) (e : Δ[1] ⟶ K) :
    coneSpace p ⟶ X :=
  pullback.fst _ _ ≫
    lift (const (SSet.stdSimplex.obj₀Equiv.symm 0))
      (lift (const (SSet.stdSimplex.obj₀Equiv.symm 0) ≫ e) (𝟙 _) ≫ (ihom.ev K).app _) ≫
    (ihom.ev Δ[1]).app X

/-- `legStart` reads the vertex `(0, 0)` of the cone's naturality square along `e`. -/
lemma AmbiBCSanity.legStart_app {K X : SSet.{u}} (p : K ⟶ X) (e : Δ[1] ⟶ K)
    (c : (coneSpace p) _⦋0⦌) :
    (legStart p e).app _ c =
      X.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op (squareTriangle (coneSquare c e) 0) := by
  apply yonedaEquiv.symm.injective
  rw [← yonedaEquiv_symm_naturality_left, squareTriangle, Equiv.symm_apply_apply,
    ← yonedaEquiv_symm_comp, legStart, ← Category.assoc, yonedaEquiv_symm_comp]
  change yonedaEquiv.symm (coneLegs c) ≫ _ = _
  unfold coneSquare
  rw [uncurry_eq, uncurry_eq]
  have hM (i : Fin 2) : SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) ≫
      lift (yonedaEquiv.symm (SSet.stdSimplex.triangle (n := 1) 0 (1 - i) 1 (Fin.zero_le _)
          (Fin.le_last _)))
        (yonedaEquiv.symm (SSet.stdSimplex.triangle (n := 1) 0 i 1 (Fin.zero_le _)
          (Fin.le_last _))) =
      lift (const (SSet.stdSimplex.obj₀Equiv.symm 0))
        (const (SSet.stdSimplex.obj₀Equiv.symm 0)) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, lift_fst, yonedaEquiv_symm_naturality_left,
        yonedaEquiv_symm_zero]
      apply congrArg
      apply SSet.stdSimplex.ext
      intro j
      fin_cases i <;> fin_cases j <;> rfl
    · rw [Category.assoc, lift_snd, lift_snd, yonedaEquiv_symm_naturality_left,
        yonedaEquiv_symm_zero]
      apply congrArg
      apply SSet.stdSimplex.ext
      intro j
      fin_cases i <;> fin_cases j <;> rfl
  rw [reassoc_of% hM]
  have ht {Z : SSet.{u}} (h : Δ[0] ⟶ Z) :
      const (SSet.stdSimplex.obj₀Equiv.symm 0) ≫ SSet.stdSimplex.isTerminalObj₀.from Δ[1] ≫ h =
        h := by
    rw [← Category.assoc, SSet.stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (𝟙 _), Category.id_comp]
  simp only [lift_whiskerLeft_assoc, comp_lift_assoc, ht]
  ext n y
  rfl

/-- The map `X ⟶ X^{Δ¹}` to constant paths. -/
noncomputable abbrev AmbiBCSanity.constPath (X : SSet.{u}) : X ⟶ sHom Δ[1] X :=
  X.toEHomStdSimplexZero ≫ eHomWhiskerRight SSet (SSet.stdSimplex.isTerminalObj₀.from Δ[1]) X

/-- A constant path evaluates to its value at either end. -/
lemma AmbiBCSanity.constPath_evVertex (X : SSet.{u}) (i : Fin 2) :
    constPath X ≫ X.evVertex i = X.toEHomStdSimplexZero := by
  rw [constPath, evVertex, Category.assoc, ← eHomWhiskerRight_comp,
    SSet.stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (𝟙 _), eHomWhiskerRight_id, Category.comp_id]

/-- Over a constant diagram at `x`, the constant cone with apex `x` has its legs starting
at `x`. -/
lemma AmbiBCSanity.exists_legStart_eq_of_const {K X : SSet.{u}} (x : X _⦋0⦌) (p : K ⟶ X)
    (hp : p = const x) (e : Δ[1] ⟶ K) :
    ∃ w : (coneSpace p) _⦋0⦌, (legStart p e).app _ w = x := by
  subst hp
  let ℓ : Δ[0] ⟶ (ihom K).obj (sHom Δ[1] X) := curry (const x ≫ constPath X)
  have hcond : ℓ ≫ lift ((ihom K).map (X.evVertex 0)) ((ihom K).map (X.evVertex 1)) =
      const x ≫ lift (curry (snd K X ≫ X.toEHomStdSimplexZero))
        (const (diagramVertex (const x ≫ X.toEHomStdSimplexZero))) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, Category.assoc, lift_fst, ← curry_natural_right,
        ← curry_natural_left, whiskerLeft_snd_assoc, Category.assoc, constPath_evVertex,
        ← Category.assoc, comp_const]
    · rw [Category.assoc, lift_snd, Category.assoc, lift_snd, ← curry_natural_right,
        Category.assoc, constPath_evVertex, comp_const, diagramVertex, ← yonedaEquiv_symm_zero,
        Equiv.symm_apply_apply, ← Category.assoc, comp_const]
  refine ⟨yonedaEquiv (pullback.lift ℓ (const x) hcond), ?_⟩
  rw [← yonedaEquiv_comp, legStart, pullback.lift_fst_assoc]
  apply yonedaEquiv.symm.injective
  rw [Equiv.symm_apply_apply, yonedaEquiv_symm_zero]
  ext n y
  change X.map (𝟙 n) _ = _
  rw [Functor.map_id_apply]
  rfl

/-- A contractible simplicial set has a vertex. -/
lemma AmbiBCSanity.nonempty_vertex_of_trivialFibrations {H : SSet.{u}}
    (hH : trivialFibrations (toUnit H)) : Nonempty (H _⦋0⦌) := by
  have sq : CommSq (Subcomplex.isInitialBot.to H) (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
      (toUnit _) (toUnit _) := ⟨Subsingleton.elim _ _⟩
  have := hH (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (MorphismProperty.monomorphisms.infer_property _)
  exact ⟨yonedaEquiv sq.lift⟩

/-- The edge `0 ⟶ 1` of `Δ[1]`. -/
noncomputable abbrev edge₀₁ : Edge (X := (Δ[1] : SSet.{u})) (SSet.stdSimplex.obj₀Equiv.symm 0)
    (SSet.stdSimplex.obj₀Equiv.symm 1) :=
  ⟨SSet.stdSimplex.edge 1 0 1 (by decide), SSet.stdSimplex.ext _ _ (by decide),
    SSet.stdSimplex.ext _ _ (by decide)⟩

/-- The square of `Δ[1]` with apex `0` over the cospan `1 = 1 = 1` (both 2-simplices `s₁(0 ⟶ 1)`)
is not a pullback square. A limit cone over the cospan would receive an edge from the constant
cone at `1`; reading the legs at the apex end gives an edge `1 ⟶ 0` of `Δ[1]`. -/
theorem not_isPullbackSquare_compId_edge₀₁ :
    ¬ IsPullbackSquare (Edge.CompStruct.compId edge₀₁.{u}) (Edge.CompStruct.compId edge₀₁.{u}) := by
  rintro ⟨c, h₂, -, -, -, hc⟩
  have hc0 : (legStart _ horn₂₂.ι₀₂).app _ c = SSet.stdSimplex.obj₀Equiv.symm 0 := by
    rw [legStart_app, h₂]
    apply SSet.stdSimplex.ext
    intro j
    fin_cases j
    rfl
  have hp : hornCospan (Edge.id (SSet.stdSimplex.obj₀Equiv.symm 1))
      (Edge.id (SSet.stdSimplex.obj₀Equiv.symm 1)) =
        const (SSet.stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{u}) _⦋0⦌) := by
    apply horn₂₂.isPushout.hom_ext
    · rw [hornCospan, horn₂₂.isPushout.inl_desc, Edge.id_edge,
        ← SSet.stdSimplex.σ_comp_yonedaEquiv_symm, yonedaEquiv_symm_zero, comp_const, comp_const]
    · rw [hornCospan, horn₂₂.isPushout.inr_desc, Edge.id_edge,
        ← SSet.stdSimplex.σ_comp_yonedaEquiv_symm, yonedaEquiv_symm_zero, comp_const, comp_const]
  obtain ⟨w, hw⟩ := exists_legStart_eq_of_const _ _ hp horn₂₂.ι₀₂
  obtain ⟨E⟩ := nonempty_vertex_of_trivialFibrations (hc w)
  obtain ⟨ε, h1, h0⟩ := exists_edge_of_homSpace E
  refine not_edge_one_zero ((legStart _ horn₂₂.ι₀₂).app _ ε) ?_ ?_
  · rw [← δ_naturality_apply, h1, hw]
  · rw [← δ_naturality_apply, h0, hc0]

/-- `SSet.overEdge` is Mathlib's pullback of `q` along the edge `f : Δ¹ ⟶ X`. -/
theorem AmbiBCSanity.overEdge_eq_pullback (q : C ⟶ X) {x y : X _⦋0⦌} (f : Edge x y) :
    overEdge q f = pullback q (yonedaEquiv.symm f.edge) := rfl

/-- `SSet.overEdgeLift` is Mathlib's `pullback.lift`: its first leg is the homotopy and its
second the projection to `Δ¹`. -/
theorem AmbiBCSanity.overEdgeLift_fst_snd (q : C ⟶ X) {x y : X _⦋0⦌} (f : Edge x y)
    {K : SSet.{u}} (H : K ⊗ Δ[1] ⟶ C) (hH : H ≫ q = snd _ _ ≫ yonedaEquiv.symm f.edge) :
    overEdgeLift q f H hH ≫ pullback.fst _ _ = H ∧
      overEdgeLift q f H hH ≫ pullback.snd _ _ = snd _ _ :=
  ⟨pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩

/-- The unit and the Cartesian transport determine the coCartesian transport up to homotopy:
two pushforward–pullback adjunctions along `f` with the same functors, the same adjunction and
the same Cartesian transport have coCartesian transports of one class over `f`. -/
theorem FiberAdjunction.exists_common_pushHomotopyClass {C X : SSet.{u}} {q : C ⟶ X}
    [InnerFibration q] {x y : X _⦋0⦌} {f : Edge x y} (A B : FiberAdjunction q f)
    (hpush : A.push = B.push) (hpull : A.pull = B.pull) (hadj : HEq A.adj B.adj)
    (hQ : A.pullHomotopy = B.pullHomotopy) :
    ∃ P : (hoPost (fiber q x) (overEdgeSrc q f)).obj
        (CatEnrichedOrdinary.homEquiv (𝟙 (fiberQCat q x))) ⟶
        (hoPost (fiber q x) (overEdgeTgt q f)).obj (CatEnrichedOrdinary.homEquiv A.push),
      IsHomotopyClass (overEdgeLift q f A.pushHomotopy A.pushHomotopy_over) P ∧
        IsHomotopyClass (overEdgeLift q f B.pushHomotopy B.pushHomotopy_over) P := by
  obtain ⟨push, pull, H, _, _, _, _, K, _, _, _, _, adj, hA⟩ := A
  obtain ⟨push', pull', H', _, _, _, _, K', _, _, _, _, adj', hB⟩ := B
  dsimp only at hpush hpull hadj hQ
  subst hpush hpull hQ
  obtain rfl := eq_of_heq hadj
  obtain ⟨P, Q, hP, hQ, rfl⟩ := hA
  obtain ⟨P', Q', hP', hQ', rfl⟩ := hB
  obtain rfl := hQ.eq hQ'
  exact ⟨_, hP, hP'⟩

/-- The unit of a pushforward–pullback adjunction runs from the identity of `C_x` to `f_!`
followed by `f^*` (Mathlib's composition `push ≫ pull` in `SSet.QCat` is `f^* ∘ f_!`). -/
theorem AmbiBCSanity.unit_runs_to_push_comp_pull (q : C ⟶ X) [InnerFibration q]
    {x y : X _⦋0⦌} {f : Edge x y} (F : FiberAdjunction q f) :
    ∃ η : 𝟙 (fiberQCat q x) ⟶ F.push ≫ F.pull,
      η = F.adj.unit ∧ (F.push ≫ F.pull).hom = F.push.hom ≫ F.pull.hom :=
  ⟨_, rfl, rfl⟩

section CounitTransport

open InfinityCat.TwoCells AmbiBCSanity

local instance (a b : QCat.{u}) : Category (a ⟶ b) := Bicategory.homCategory a b

/-- The pullback of an inner fibration along an edge is a quasi-category. -/
theorem AmbiBCSanity.quasicat_overEdge (q : C ⟶ X) [InnerFibration q] {x y : X _⦋0⦌}
    (f : Edge x y) :
    Quasicategory (overEdge q f) := by
  have h₁ : innerFibrations (pullback.snd q (yonedaEquiv.symm f.edge)) :=
    MorphismProperty.pullback_snd _ _ (mem_innerFibrations q)
  have h₂ : innerFibrations (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) :=
    ((quasicategory_iff_of_isTerminal _ stdSimplex.isTerminalObj₀).1
      (ChainColimit.quasicategory_stdSimplex 1)).mem
  exact (quasicategory_iff_of_isTerminal (pullback.snd q (yonedaEquiv.symm f.edge) ≫
    stdSimplex.isTerminalObj₀.from _) stdSimplex.isTerminalObj₀).2
    ⟨innerFibrations.comp_mem _ _ h₁ h₂⟩

/-- A composite functor as a vertex, by postcomposition. -/
theorem AmbiBCSanity.homEquiv_comp_eq_post {A B E : QCat.{u}} (f : A ⟶ B) (s : B ⟶ E) :
    CatEnrichedOrdinary.homEquiv (f ≫ s) =
      (hoPost A.obj s.hom).obj (CatEnrichedOrdinary.homEquiv f) :=
  rfl

/-- A composite functor as a vertex, by precomposition. -/
theorem AmbiBCSanity.homEquiv_comp_eq_pre {A B E : QCat.{u}} (f : A ⟶ B) (s : B ⟶ E) :
    CatEnrichedOrdinary.homEquiv (f ≫ s) =
      (hoPre f.hom E.obj).obj (CatEnrichedOrdinary.homEquiv s) :=
  rfl

/-- Whiskering a 2-cell on the right is postcomposition. -/
theorem AmbiBCSanity.hoPost_twoCell {A B E : QCat.{u}} {f g : A ⟶ B} (m : f ⟶ g) (s : B ⟶ E) :
    CatEnrichedOrdinary.Hom.base (Bicategory.whiskerRight m s) =
      eqToHom (homEquiv_comp_eq_post f s) ≫
        (hoPost A.obj s.hom).map (CatEnrichedOrdinary.Hom.base m) ≫
          eqToHom (homEquiv_comp_eq_post g s).symm := by
  obtain ⟨h, h₀, h₁, rfl⟩ := exists_twoCell_eq m
  rw [twoCell_whiskerRight h h₀ h₁ s (by rw [← Category.assoc, h₀]; rfl)
    (by rw [← Category.assoc, h₁]; rfl)]
  exact (eqToHom_homMk_eqToHom _ _ (by apply Functor.functorHom_ext; intro d p; rfl) _ _).symm

/-- Whiskering a 2-cell on the left is precomposition. -/
theorem AmbiBCSanity.hoPre_twoCell {A B E : QCat.{u}} {f g : B ⟶ E} (m : f ⟶ g) (s : A ⟶ B) :
    CatEnrichedOrdinary.Hom.base (Bicategory.whiskerLeft s m) =
      eqToHom (homEquiv_comp_eq_pre s f) ≫
        (hoPre s.hom E.obj).map (CatEnrichedOrdinary.Hom.base m) ≫
          eqToHom (homEquiv_comp_eq_pre s g).symm := by
  obtain ⟨h, h₀, h₁, rfl⟩ := exists_twoCell_eq m
  rw [whiskerLeft_twoCell h h₀ h₁ s (by rw [← Category.assoc, ι₀_comp, Category.assoc, h₀]; rfl)
    (by rw [← Category.assoc, ι₁_comp, Category.assoc, h₁]; rfl)]
  exact (eqToHom_homMk_eqToHom _ _ (by
    change ((MonoidalClosed.pre s.hom).app E.obj).app _ (funSimplex h) = funSimplex _
    have e : ∀ {K D : SSet.{u}} (H : K ⊗ Δ[1] ⟶ D),
        funSimplex H = yonedaEquiv (MonoidalClosed.curry H) := fun H => by
      apply Functor.functorHom_ext
      intro d p
      ext z
      exact congrArg (fun t => (ConcreteCategory.hom (H.app d)) (z, t))
        (stdSimplex.ext _ _ fun i => rfl)
    rw [e, e, ← yonedaEquiv_comp, MonoidalClosed.curry_pre_app]) _ _).symm

/-- A composite, conjugated by trivial equalities. -/
theorem AmbiBCSanity.comp_eq_conj {K : Type*} [Category K] {a b c : K} (f : a ⟶ b) (g : b ⟶ c)
    (h₀ h₁ : a = a) (h₂ h₃ h₄ : b = b) (h₅ : c = c) :
    f ≫ g = eqToHom h₀ ≫ (eqToHom h₁ ≫ f ≫ eqToHom h₂) ≫ eqToHom h₃ ≫
      (eqToHom h₄ ≫ g ≫ eqToHom h₅) := by
  simp

/-- A conjugated composite, with the equalities removed. -/
theorem AmbiBCSanity.conj_comp_conj {K : Type*} [Category K] {a b c : K} (f : a ⟶ b) (g : b ⟶ c)
    (h₀ : a = a) (h₁ h₂ h₃ : b = b) (h₄ h₅ : c = c) :
    (eqToHom h₀ ≫ f ≫ eqToHom h₁) ≫ eqToHom h₂ ≫ (eqToHom h₃ ≫ g ≫ eqToHom h₄) ≫ eqToHom h₅ =
      f ≫ g := by
  simp

/-- The counit `φ_f : f_! f^* ⟶ 𝟙` is pinned by the transports: the Cartesian transport is the
coCartesian transport of `f^* d` followed by `φ_f`, as classes over `f`. -/
theorem FiberAdjunction.counit_transport {q : C ⟶ X} [InnerFibration q] {x y : X _⦋0⦌}
    {f : Edge x y} (A : FiberAdjunction q f) :
    ∃ (P : (hoPost (fiber q x) (overEdgeSrc q f)).obj
        (CatEnrichedOrdinary.homEquiv (𝟙 (fiberQCat q x))) ⟶
        (hoPost (fiber q x) (overEdgeTgt q f)).obj (CatEnrichedOrdinary.homEquiv A.push))
      (Q : (hoPost (fiber q y) (overEdgeSrc q f)).obj (CatEnrichedOrdinary.homEquiv A.pull) ⟶
        (hoPost (fiber q y) (overEdgeTgt q f)).obj
          (CatEnrichedOrdinary.homEquiv (𝟙 (fiberQCat q y)))),
      IsHomotopyClass (overEdgeLift q f A.pushHomotopy A.pushHomotopy_over) P ∧
      IsHomotopyClass (overEdgeLift q f A.pullHomotopy A.pullHomotopy_over) Q ∧
      Q = (hoPre A.pull.hom (overEdge q f)).map P ≫
        (hoPost (fiber q y) (overEdgeTgt q f)).map A.adj.counit.base := by
  obtain ⟨P, Q, hP, hQ, hPQ⟩ := A.unit_transport
  refine ⟨P, Q, hP, hQ, ?_⟩
  let E : QCat.{u} := ⟨overEdge q f, quasicat_overEdge q f⟩
  let S : fiberQCat q x ⟶ E := ObjectProperty.homMk (overEdgeSrc q f)
  let T : fiberQCat q y ⟶ E := ObjectProperty.homMk (overEdgeTgt q f)
  let P' : S ⟶ A.push ≫ T := CatEnrichedOrdinary.Hom.mk P
  let Q' : A.pull ≫ S ⟶ T := CatEnrichedOrdinary.Hom.mk Q
  have h₁ : P' = (Bicategory.leftUnitor S).inv ≫ Bicategory.whiskerRight A.adj.unit S ≫
      (Bicategory.associator A.push A.pull S).hom ≫ Bicategory.whiskerLeft A.push Q' := by
    apply CatEnrichedOrdinary.Hom.ext
    change P = CatEnrichedOrdinary.Hom.base (Bicategory.leftUnitor S).inv ≫
      CatEnrichedOrdinary.Hom.base (Bicategory.whiskerRight A.adj.unit S) ≫
      CatEnrichedOrdinary.Hom.base (Bicategory.associator A.push A.pull S).hom ≫
      CatEnrichedOrdinary.Hom.base (Bicategory.whiskerLeft A.push Q')
    have el : CatEnrichedOrdinary.Hom.base (Bicategory.leftUnitor S).inv =
        eqToHom (congrArg _ (Category.id_comp S).symm) :=
      CatEnrichedOrdinary.Hom.base_eqToHom (Category.id_comp S).symm
    have ea : CatEnrichedOrdinary.Hom.base (Bicategory.associator A.push A.pull S).hom =
        eqToHom (congrArg _ (Category.assoc A.push A.pull S)) :=
      CatEnrichedOrdinary.Hom.base_eqToHom (Category.assoc A.push A.pull S)
    rw [hPQ]
    refine Eq.trans ?_ (congrArg₂ (· ≫ ·) el (congrArg₂ (· ≫ ·)
      (hoPost_twoCell A.adj.unit S) (congrArg₂ (· ≫ ·) ea (hoPre_twoCell Q' A.push)))).symm
    exact comp_eq_conj _ _ _ _ _ _ _ _
  have h₂ : Bicategory.whiskerLeft A.pull P' ≫ (Bicategory.associator A.pull A.push T).inv ≫
      Bicategory.whiskerRight A.adj.counit T ≫ (Bicategory.leftUnitor T).hom = Q' := by
    rw [h₁]
    exact AmbiBCSanity.counit_of_unit A.adj Q'
  have el : CatEnrichedOrdinary.Hom.base (Bicategory.leftUnitor T).hom =
      eqToHom (congrArg _ (Category.id_comp T)) :=
    CatEnrichedOrdinary.Hom.base_eqToHom (Category.id_comp T)
  have ea : CatEnrichedOrdinary.Hom.base (Bicategory.associator A.pull A.push T).inv =
      eqToHom (congrArg _ (Category.assoc A.pull A.push T).symm) :=
    CatEnrichedOrdinary.Hom.base_eqToHom (Category.assoc A.pull A.push T).symm
  exact (congrArg CatEnrichedOrdinary.Hom.base h₂).symm.trans
    ((congrArg₂ (· ≫ ·) (hoPre_twoCell P' A.pull) (congrArg₂ (· ≫ ·) ea (congrArg₂ (· ≫ ·)
      (hoPost_twoCell A.adj.counit T) el))).trans (conj_comp_conj _ _ _ _ _ _ _ _))

namespace AmbiBCSanity

variable (m : ℕ) {X : SSet.{u}}

/-- The projection of a constant family with fibre `Δ[m]` is an inner fibration. -/
theorem innerFibration_constantFamily : InnerFibration (snd (Δ[m] : SSet.{u}) X) := by
  have : InnerFibration (stdSimplex.isTerminalObj₀.from (Δ[m] : SSet.{u})) :=
    (quasicategory_iff_of_isTerminal _ stdSimplex.isTerminalObj₀).1
      (ChainColimit.quasicategory_stdSimplex m)
  refine ⟨fun A B i hi => ⟨fun {a b} sq => ?_⟩⟩
  have := this.mem i hi
  have sq' : CommSq (a ≫ fst (Δ[m] : SSet.{u}) X) i (stdSimplex.isTerminalObj₀.from _)
      (stdSimplex.isTerminalObj₀.from B) := ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  obtain ⟨⟨l⟩⟩ := HasLiftingProperty.sq_hasLift sq'
  exact ⟨⟨{ l := lift l.l b
            fac_left := by
              refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
              · rw [Category.assoc, lift_fst, l.fac_left]
              · rw [Category.assoc, lift_snd, sq.w]
            fac_right := lift_snd _ _ }⟩⟩

variable {x y : X _⦋0⦌} (f : Edge x y)

/-- The identification of the fibers of a constant family. -/
noncomputable def constTransport (x y : X _⦋0⦌) :
    fiber (snd (Δ[m] : SSet.{u}) X) x ⟶ fiber (snd (Δ[m] : SSet.{u}) X) y :=
  pullback.lift (lift (pullback.fst _ _ ≫ fst _ _) (const y)) (pullback.snd _ _)
    (by rw [lift_snd, comp_const])

/-- The inclusion of a fibre of a constant family is `c ↦ (c, x)`. -/
theorem constFamily_fst (x : X _⦋0⦌) :
    pullback.fst (snd (Δ[m] : SSet.{u}) X) (const (X := Δ[0]) x) =
      lift (pullback.fst _ _ ≫ fst _ _) (const x) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [lift_fst]
  · rw [lift_snd, pullback.condition, comp_const]

/-- The identification sends `(c, x)` to `(c, y)`. -/
theorem constTransport_fst (x y : X _⦋0⦌) :
    constTransport m x y ≫ pullback.fst _ _ = lift (pullback.fst _ _ ≫ fst _ _) (const y) :=
  pullback.lift_fst _ _ _

/-- The identifications are inverse to each other. -/
theorem constTransport_comp (x y : X _⦋0⦌) :
    constTransport m x y ≫ constTransport m y x = 𝟙 _ := by
  refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [Category.assoc, constTransport_fst, Category.id_comp, comp_lift, ← Category.assoc,
    constTransport_fst, lift_fst, comp_const]
  exact (constFamily_fst m x).symm

/-- The transport `(c, t) ↦ (c, f t)`. -/
noncomputable def constHomotopy (z : X _⦋0⦌) :
    fiber (snd (Δ[m] : SSet.{u}) X) z ⊗ Δ[1] ⟶ Δ[m] ⊗ X :=
  lift (fst _ _ ≫ pullback.fst _ _ ≫ fst _ _) (snd _ _ ≫ yonedaEquiv.symm f.edge)

/-- The ends of the transport. -/
theorem constHomotopy_at (z : X _⦋0⦌) (k : Fin 2) :
    lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm k)) ≫ constHomotopy m f z =
      lift (pullback.fst _ _ ≫ fst _ _) (const (![x, y] k)) := by
  rw [constHomotopy, comp_lift, ← Category.assoc, lift_fst, Category.id_comp,
    ← Category.assoc, lift_snd, const_comp]
  congr 2
  fin_cases k
  · change X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op f.edge = x
    rw [show SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1 by decide]
    exact f.src_eq
  · change X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op f.edge = y
    rw [show SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ 0 by decide]
    exact f.tgt_eq

/-- The fibre component of the transport is degenerate. -/
theorem constHomotopy_degenerate (z : X _⦋0⦌) (c : (fiber (snd (Δ[m] : SSet.{u}) X) z) _⦋0⦌) :
    (fst (Δ[m] : SSet.{u}) X).app _
        (yonedaEquiv (lift (const c) (𝟙 Δ[1]) ≫ constHomotopy m f z)) 0 =
      (fst (Δ[m] : SSet.{u}) X).app _
        (yonedaEquiv (lift (const c) (𝟙 Δ[1]) ≫ constHomotopy m f z)) 1 := by
  rw [← yonedaEquiv_comp, constHomotopy, Category.assoc, lift_fst, ← Category.assoc, lift_fst,
    const_comp]
  rfl

end AmbiBCSanity

open AmbiBCSanity in
/-- A constant family with fibre `Δ[m]` over any base, the simplest fibration that is both
Cartesian and coCartesian, has an adjunction `f_! ⊣ f^*` along every edge of the base. -/
theorem exists_fiberAdjunction_constantFamily (m : ℕ) (X : SSet.{u}) {x y : X _⦋0⦌}
    (f : Edge x y) : ∃ _ : InnerFibration (snd (Δ[m] : SSet.{u}) X),
      Nonempty (FiberAdjunction (snd (Δ[m] : SSet.{u}) X) f) := by
  have := innerFibration_constantFamily m (X := X)
  let q := snd (Δ[m] : SSet.{u}) X
  let l : fiberQCat q x ⟶ fiberQCat q y := ObjectProperty.homMk (constTransport m x y)
  let r : fiberQCat q y ⟶ fiberQCat q x := ObjectProperty.homMk (constTransport m y x)
  have hlr : 𝟙 (fiberQCat q x) = l ≫ r :=
    ObjectProperty.hom_ext _ (constTransport_comp m x y).symm
  have hrl : r ≫ l = 𝟙 (fiberQCat q y) := ObjectProperty.hom_ext _ (constTransport_comp m y x)
  let e := Bicategory.Equivalence.mkOfAdjointifyCounit (eqToIso hlr) (eqToIso hrl)
  refine ⟨this, ⟨{
    push := l
    pull := r
    pushHomotopy := constHomotopy m f x
    pushHomotopy_over := lift_snd _ _
    pushHomotopy_zero := by
      rw [constHomotopy_at]; exact (constFamily_fst m x).symm
    pushHomotopy_one := by
      rw [constHomotopy_at]; exact (constTransport_fst m x y).symm
    pushHomotopy_cocartesian := fun c =>
      HornStdSimplex.isCocartesianEdge_snd _ (constHomotopy_degenerate m f x c)
    pullHomotopy := constHomotopy m f y
    pullHomotopy_over := lift_snd _ _
    pullHomotopy_zero := by
      rw [constHomotopy_at]; exact (constTransport_fst m y x).symm
    pullHomotopy_one := by
      rw [constHomotopy_at]; exact (constFamily_fst m y).symm
    pullHomotopy_cartesian := fun d =>
      HornStdSimplex.isCartesianEdge_snd _ (constHomotopy_degenerate m f y d)
    adj := { unit := e.unit.hom
             counit := e.counit.hom
             left_triangle := e.left_triangle_hom
             right_triangle := e.right_triangle_hom }
    unit_transport := ?_ }⟩⟩
  obtain ⟨P, hP⟩ := exists_isHomotopyClass (𝟙 (fiberQCat q x)) l (overEdgeSrc _ _)
    (overEdgeTgt _ _) _
    (overEdgeLift_zero _ f (constHomotopy m f x) (lift_snd _ _) _
      (by rw [constHomotopy_at]; exact (constFamily_fst m x).symm))
    (overEdgeLift_one _ f (constHomotopy m f x) (lift_snd _ _) _
      (by rw [constHomotopy_at]; exact (constTransport_fst m x y).symm))
  obtain ⟨Q, hQ⟩ := exists_isHomotopyClass r (𝟙 (fiberQCat q y)) (overEdgeSrc _ _)
    (overEdgeTgt _ _) _
    (overEdgeLift_zero _ f (constHomotopy m f y) (lift_snd _ _) _
      (by rw [constHomotopy_at]; exact (constTransport_fst m y x).symm))
    (overEdgeLift_one _ f (constHomotopy m f y) (lift_snd _ _) _
      (by rw [constHomotopy_at]; exact (constFamily_fst m y).symm))
  refine ⟨P, Q, hP, hQ, hP.eq ?_⟩
  dsimp only [e, Bicategory.Equivalence.mkOfAdjointifyCounit]
  erw [eqToIso.hom, base_eqToHom, eqToHom_map]
  have hw : constHomotopy m f x = constTransport m x y ▷ Δ[1] ≫ constHomotopy m f y := by
    rw [constHomotopy, constHomotopy, comp_lift, whiskerRight_snd_assoc]
    congr 1
    rw [whiskerRight_fst_assoc, ← Category.assoc (constTransport m x y), constTransport_fst,
      lift_fst]
  rw [overEdgeLift_whisker _ _ _ (constHomotopy m f y) (lift_snd _ _)
    (constHomotopy m f x) (lift_snd _ _) hw]
  exact (hQ.hoPre _).eqToHom_comp _

end CounitTransport

end SSet

universe uNP

open CategoryTheory Simplicial Opposite SSet Limits MonoidalCategory CartesianMonoidalCategory

namespace AmbidexterityBeckChevalleyModels

namespace Collage

/-- The doubling map `n ↦ 2 * n` on `ℕ`, the left adjoint. -/
def dbl (n : ℕ) : ℕ := 2 * n

/-- The halving map `n ↦ n / 2` on `ℕ`, the right adjoint. -/
def hlv (n : ℕ) : ℕ := n / 2

/-- Doubling is left adjoint to halving: `2 a ≤ b ↔ a ≤ b / 2`. -/
theorem gc_dbl_hlv : GaloisConnection dbl hlv := fun a b => by
  simp only [dbl, hlv]
  omega

/-- Halving after doubling is the identity: the unit `a ≤ (2 a) / 2` is an equality. -/
theorem hlv_dbl (a : ℕ) : hlv (dbl a) = a := by
  simp only [dbl, hlv]
  omega

/-- Doubling after halving is not the identity: the counit `2 (1 / 2) ≤ 1` is strict. -/
theorem dbl_hlv_one : dbl (hlv 1) ≠ 1 := by decide

end Collage

namespace NervePoset

/-- The `j`-th vertex of an `n`-simplex. -/
def vertex (K : SSet.{uNP}) {n : ℕ} (x : K _⦋n⦌) (j : Fin (n + 1)) : K _⦋0⦌ :=
  K.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op x

/-- The edge from the `j`-th to the `k`-th vertex of an `n`-simplex, for `j ≤ k`. -/
def edgeOf (K : SSet.{uNP}) {n : ℕ} (x : K _⦋n⦌) (j k : Fin (n + 1)) (hjk : j ≤ k) : K _⦋1⦌ :=
  K.map (SimplexCategory.mkOfLe j k hjk).op x

/-- The vertices of a simplex after a simplicial operator are vertices of the simplex. -/
theorem vertex_map (K : SSet.{uNP}) {m n : ℕ} (g : ⦋m⦌ ⟶ ⦋n⦌) (x : K _⦋n⦌) (j : Fin (m + 1)) :
    vertex K (K.map g.op x) j = vertex K x (g.toOrderHom j) := by
  have : SimplexCategory.const ⦋0⦌ ⦋m⦌ j ≫ g = SimplexCategory.const ⦋0⦌ ⦋n⦌ (g.toOrderHom j) :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by fin_cases i; rfl))
  simp only [vertex, ← Functor.map_comp_apply, ← op_comp, this]

/-- The source of `edgeOf x j k` is the vertex `j`. -/
theorem edgeOf_zero (K : SSet.{uNP}) {n : ℕ} (x : K _⦋n⦌) (j k : Fin (n + 1)) (hjk : j ≤ k) :
    K.δ 1 (edgeOf K x j k hjk) = vertex K x j := by
  have : SimplexCategory.δ 1 ≫ SimplexCategory.mkOfLe j k hjk = SimplexCategory.const ⦋0⦌ ⦋n⦌ j :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by fin_cases i; rfl))
  simp only [edgeOf, vertex, SimplicialObject.δ, ← Functor.map_comp_apply, ← op_comp, this]

/-- The target of `edgeOf x j k` is the vertex `k`. -/
theorem edgeOf_one (K : SSet.{uNP}) {n : ℕ} (x : K _⦋n⦌) (j k : Fin (n + 1)) (hjk : j ≤ k) :
    K.δ 0 (edgeOf K x j k hjk) = vertex K x k := by
  have : SimplexCategory.δ 0 ≫ SimplexCategory.mkOfLe j k hjk = SimplexCategory.const ⦋0⦌ ⦋n⦌ k :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by fin_cases i; rfl))
  simp only [edgeOf, vertex, SimplicialObject.δ, ← Functor.map_comp_apply, ← op_comp, this]

/-- A vertex function into a preorder that increases along edges increases along the vertices
of every simplex. -/
theorem monotone_vertex (K : SSet.{uNP}) {P : Type uNP} [Preorder P] (φ : K _⦋0⦌ → P)
    (hφ : ∀ e : K _⦋1⦌, φ (K.δ 1 e) ≤ φ (K.δ 0 e)) {n : ℕ} (x : K _⦋n⦌) :
    Monotone fun j => φ (vertex K x j) := fun j k hjk => by
  have := hφ (edgeOf K x j k hjk)
  rwa [edgeOf_zero, edgeOf_one] at this

/-- The map `K ⟶ nerve P` into the nerve of a preorder with a given vertex function that
increases along edges: an `n`-simplex goes to the chain of the values at its vertices. -/
def toNerve (K : SSet.{uNP}) {P : Type uNP} [Preorder P] (φ : K _⦋0⦌ → P)
    (hφ : ∀ e : K _⦋1⦌, φ (K.δ 1 e) ≤ φ (K.δ 0 e)) : K ⟶ nerve P where
  app n := TypeCat.ofHom fun x => (monotone_vertex K φ hφ (n := n.unop.len) x).functor
  naturality {n m} g := by
    ext x j
    change φ (vertex K (K.map g x) j) = φ (vertex K x (g.unop.toOrderHom j))
    rw [← vertex_map]
    rfl

/-- The value of `toNerve` at a vertex. -/
theorem toNerve_vertex (K : SSet.{uNP}) {P : Type uNP} [Preorder P] (φ : K _⦋0⦌ → P)
    (hφ : ∀ e : K _⦋1⦌, φ (K.δ 1 e) ≤ φ (K.δ 0 e)) (v : K _⦋0⦌) :
    ((toNerve K φ hφ).app _ v).obj 0 = φ v := by
  change φ (K.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op v) = φ v
  congr 1
  have : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by fin_cases i; rfl))
  rw [this, op_id, Functor.map_id_apply]

/-- Maps into the nerve of a preorder agreeing on vertices are equal. -/
theorem nerve_hom_ext {K : SSet.{uNP}} {P : Type uNP} [Preorder P] {f g : K ⟶ nerve P}
    (h : ∀ v : K _⦋0⦌, (f.app _ v).obj 0 = (g.app _ v).obj 0) : f = g := by
  ext ⟨n⟩ x j
  induction n using SimplexCategory.rec with | _ n => ?_
  have hf := congrArg (fun F => (F : ComposableArrows P 0).obj 0)
    (NatTrans.naturality_apply f (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op x)
  have hg := congrArg (fun F => (F : ComposableArrows P 0).obj 0)
    (NatTrans.naturality_apply g (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op x)
  change (f.app _ x).obj j = (g.app _ x).obj j
  exact (hf.symm.trans (h _)).trans hg

/-- The `j`-th vertex of the image of a simplex under a map into a standard simplex. -/
theorem vertex_app_apply_eq {K : SSet.{uNP}} {m k : ℕ} (f : K ⟶ Δ[m]) (x : K _⦋k⦌)
    (j : Fin (k + 1)) :
    f.app _ x j = f.app _ (K.map (SimplexCategory.const ⦋0⦌ ⦋k⦌ j).op x) 0 := by
  rw [NatTrans.naturality_apply]
  rfl

/-- A map into a standard simplex is determined by its values on vertices. -/
theorem nerveMapToSimplex_ext {K : SSet.{uNP}} {m : ℕ} {f g : K ⟶ Δ[m]}
    (h : ∀ v : K _⦋0⦌, f.app _ v = g.app _ v) : f = g := by
  ext ⟨k⟩ x
  induction k using SimplexCategory.rec with | _ k => ?_
  apply SSet.stdSimplex.ext
  intro j
  change f.app _ x j = g.app _ x j
  rw [vertex_app_apply_eq f, vertex_app_apply_eq g, h]

/-- Every vertex of `Δ[n + 2]` lies in each horn `Λ[n + 2, i]`. -/
theorem horn_ι_const {n : ℕ} (i : Fin (n + 3)) (w : (Δ[n + 2] : SSet.{uNP}) _⦋0⦌) :
    Λ[n + 2, i].ι.app _ (horn.const n i (w 0) (op ⦋0⦌)) = w :=
  SSet.stdSimplex.ext _ _ fun k => by fin_cases k; rfl

/-- Every map from a quasi-category to a standard simplex is an inner fibration: inner horns
fill in the source, and the filler lies over the given simplex since maps into `Δ[m]` are
determined by vertices, all of which lie in the horn. -/
theorem innerFibration_to_stdSimplex {Q : SSet.{uNP}} [Quasicategory Q] {m : ℕ} (q : Q ⟶ Δ[m]) :
    InnerFibration q := by
  refine ⟨fun A B i hi => ?_⟩
  obtain ⟨j, h0, hn⟩ := hi
  refine ⟨fun {a b} sq => ?_⟩
  obtain ⟨l, hl⟩ := Quasicategory.hornFilling' a h0 hn
  refine ⟨⟨{ l := l, fac_left := hl.symm, fac_right := ?_ }⟩⟩
  refine nerveMapToSimplex_ext fun w => ?_
  rw [← horn_ι_const j w]
  have := congrArg (fun φ => φ.app _ (horn.const _ j (w 0) (op ⦋0⦌))) sq.w
  rw [hl] at this
  exact this

/-- Along an edge, the vertex values of a map into the nerve of a preorder increase. -/
theorem nerve_vertex_le {K : SSet.{uNP}} {P : Type uNP} [Preorder P] (g : K ⟶ nerve P)
    (e : K _⦋1⦌) : ((g.app _ (K.δ 1 e)).obj 0) ≤ ((g.app _ (K.δ 0 e)).obj 0) := by
  simp only [SimplicialObject.δ, NatTrans.naturality_apply]
  exact ((g.app _ e).map (homOfLE (show (0 : Fin 2) ≤ 1 by decide))).le

/-- Along an edge, the vertex values of a map into a standard simplex increase. -/
theorem stdSimplex_vertex_le {K : SSet.{uNP}} {m : ℕ} (g : K ⟶ Δ[m]) (e : K _⦋1⦌) :
    g.app _ (K.δ 1 e) 0 ≤ g.app _ (K.δ 0 e) 0 := by
  simp only [SimplicialObject.δ, NatTrans.naturality_apply]
  exact SSet.stdSimplex.monotone_apply (g.app _ e) (show (0 : Fin 2) ≤ 1 by decide)

/-- A vertex of a horn of dimension at least 2 is the constant simplex at its value. -/
theorem horn_vertex_eq_const {n : ℕ} {i : Fin (n + 3)} (w : (Λ[n + 2, i] : SSet.{uNP}) _⦋0⦌) :
    w = horn.const n i (w.val 0) (op ⦋0⦌) :=
  Subtype.ext (SSet.stdSimplex.ext _ _ fun k => by fin_cases k; rfl)

/-- The vertex values of a horn in the nerve of a preorder. -/
def hornVertexN {n : ℕ} {i : Fin (n + 3)} {P : Type uNP} [Preorder P]
    (σ : (Λ[n + 2, i] : SSet.{uNP}) ⟶ nerve P) (j : Fin (n + 3)) : P :=
  (σ.app _ (horn.const n i j (op ⦋0⦌))).obj 0

/-- A horn in the nerve of a preorder with monotone vertex values extends to the simplex. -/
theorem exists_fill_nerve {n : ℕ} {i : Fin (n + 3)} {P : Type uNP} [Preorder P]
    (σ : (Λ[n + 2, i] : SSet.{uNP}) ⟶ nerve P) (hmono : Monotone (hornVertexN σ)) :
    ∃ l : Δ[n + 2] ⟶ nerve P, Λ[n + 2, i].ι ≫ l = σ := by
  refine ⟨toNerve _ (fun w => hornVertexN σ (w 0)) fun e => hmono
    (SSet.stdSimplex.monotone_apply e (show (0 : Fin 2) ≤ 1 by decide)), ?_⟩
  refine nerve_hom_ext fun v => ?_
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, toNerve_vertex]
  conv_rhs => rw [horn_vertex_eq_const v]
  rfl

/-- The two ends of an edge of a horn in a nerve are the corresponding horn vertex values. -/
theorem hornVertexN_edge {n : ℕ} {i : Fin (n + 3)} {P : Type uNP} [Preorder P]
    (σ : (Λ[n + 2, i] : SSet.{uNP}) ⟶ nerve P) (j j' : Fin (n + 3)) (hjj' : j ≤ j')
    (H : ({i, j, j'} : Finset (Fin (n + 3))).card ≤ n + 2) :
    (σ.app _ (horn.edge (n + 2) i j j' hjj' H)).obj 0 = hornVertexN σ j ∧
      (σ.app _ (horn.edge (n + 2) i j j' hjj' H)).obj 1 = hornVertexN σ j' := by
  have e₀ : (Λ[n + 2, i] : SSet.{uNP}).δ 1 (horn.edge (n + 2) i j j' hjj' H) =
      horn.const n i j (op ⦋0⦌) :=
    Subtype.ext (SSet.stdSimplex.ext _ _ fun k => by fin_cases k; rfl)
  have e₁ : (Λ[n + 2, i] : SSet.{uNP}).δ 0 (horn.edge (n + 2) i j j' hjj' H) =
      horn.const n i j' (op ⦋0⦌) :=
    Subtype.ext (SSet.stdSimplex.ext _ _ fun k => by fin_cases k; rfl)
  constructor
  · rw [hornVertexN, ← e₀, SimplicialObject.δ, NatTrans.naturality_apply]
    rfl
  · rw [hornVertexN, ← e₁, SimplicialObject.δ, NatTrans.naturality_apply]
    rfl

/-- Along an edge of a horn in a nerve the vertex values increase. -/
theorem hornVertexN_le {n : ℕ} {i : Fin (n + 3)} {P : Type uNP} [Preorder P]
    (σ : (Λ[n + 2, i] : SSet.{uNP}) ⟶ nerve P) (j j' : Fin (n + 3)) (hjj' : j ≤ j')
    (H : ({i, j, j'} : Finset (Fin (n + 3))).card ≤ n + 2) :
    hornVertexN σ j ≤ hornVertexN σ j' := by
  obtain ⟨h₀, h₁⟩ := hornVertexN_edge σ j j' hjj' H
  rw [← h₀, ← h₁]
  exact ((σ.app _ (horn.edge (n + 2) i j j' hjj' H)).map
    (homOfLE (show (0 : Fin 2) ≤ 1 by decide))).le

/-- A map into `Δ[m]` increases along the vertices of `Δ[n]`. -/
theorem stdSimplex_vertex_mono {n m : ℕ} (τ : Δ[n] ⟶ (Δ[m] : SSet.{uNP})) {j k : Fin (n + 1)}
    (hjk : j ≤ k) :
    τ.app _ (SSet.stdSimplex.obj₀Equiv.symm j) 0 ≤
      τ.app _ (SSet.stdSimplex.obj₀Equiv.symm k) 0 := by
  have := SSet.stdSimplex.monotone_apply (τ.app _ (SSet.yonedaEquiv (𝟙 Δ[n]))) hjk
  beta_reduce at this
  rw [vertex_app_apply_eq τ _ j, vertex_app_apply_eq τ _ k] at this
  have ej : ∀ i, (Δ[n] : SSet.{uNP}).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op
      (SSet.yonedaEquiv (𝟙 Δ[n])) = SSet.stdSimplex.obj₀Equiv.symm i := fun i =>
    SSet.stdSimplex.ext _ _ fun k => by fin_cases k; rfl
  rwa [ej, ej] at this

/-- An edge `p ≤ p'` of the nerve of a preorder is coCartesian for a map `q` to `Δ[m]` given on
vertices by `qv`, when every `r ≥ p` with `qv p' ≤ qv r` lies above `p'`. -/
theorem isCocartesianEdge_nerve {P : Type uNP} [Preorder P] {m : ℕ} (q : nerve P ⟶ Δ[m])
    (qv : P → Fin (m + 1)) (hq : ∀ c : (nerve P) _⦋0⦌, q.app _ c 0 = qv (c.obj 0))
    (e : (nerve P) _⦋1⦌) (he : ∀ r, e.obj 0 ≤ r → qv (e.obj 1) ≤ qv r → e.obj 1 ≤ r) :
    IsCocartesianEdge q e := by
  intro n σ τ hσ sq
  have hτ : ∀ j, qv (hornVertexN σ j) =
      τ.app _ (Λ[n + 2, 0].ι.app _ (horn.const n 0 j (op ⦋0⦌))) 0 := fun j => by
    rw [hornVertexN, ← hq]
    exact congrArg (fun φ => φ.app _ (horn.const n 0 j (op ⦋0⦌)) 0) sq.w
  obtain ⟨l, hl⟩ := exists_fill_nerve σ (fun j j' hjj' => by
    by_cases H : ({0, j, j'} : Finset (Fin (n + 3))).card ≤ n + 2
    · exact hornVertexN_le σ j j' hjj' H
    · have hc : ({0, j, j'} : Finset (Fin (n + 3))).card ≤ 3 := Finset.card_le_three
      obtain rfl : n = 0 := by omega
      have hj : j = 1 ∧ j' = 2 := by
        revert H hjj'
        revert j j'
        decide
      obtain ⟨rfl, rfl⟩ := hj
      obtain ⟨h₀, h₁⟩ := hornVertexN_edge σ 0 1 (Fin.zero_le _) (by decide)
      rw [hσ] at h₀ h₁
      rw [← h₁]
      refine he _ (h₀ ▸ hornVertexN_le σ 0 2 (Fin.zero_le _) (by decide)) ?_
      rw [h₁, hτ, hτ]
      have e₁ : Λ[0 + 2, 0].ι.app _ (horn.const 0 0 1 (op ⦋0⦌)) =
          SSet.stdSimplex.obj₀Equiv.symm 1 :=
        SSet.stdSimplex.ext _ _ fun k => by fin_cases k; rfl
      have e₂ : Λ[0 + 2, 0].ι.app _ (horn.const 0 0 2 (op ⦋0⦌)) =
          SSet.stdSimplex.obj₀Equiv.symm 2 :=
        SSet.stdSimplex.ext _ _ fun k => by fin_cases k; rfl
      rw [e₁, e₂]
      exact stdSimplex_vertex_mono τ (show (1 : Fin 3) ≤ 2 by decide))
  refine ⟨⟨{ l := l, fac_left := hl, fac_right := ?_ }⟩⟩
  refine nerveMapToSimplex_ext fun w => ?_
  rw [← horn_ι_const 0 w]
  have := congrArg (fun φ => φ.app _ (horn.const _ 0 (w 0) (op ⦋0⦌))) sq.w
  rw [← hl] at this
  exact this

/-- The vertices of an edge `Δ[1] ⟶ nerve P` are its values at the vertices of `Δ[1]`. -/
theorem yonedaEquiv_obj {P : Type uNP} [Preorder P] (g : Δ[1] ⟶ nerve P) (j : Fin 2) :
    (SSet.yonedaEquiv g).obj j = (g.app _ (SSet.stdSimplex.obj₀Equiv.symm j)).obj 0 := by
  have e : (Δ[1] : SSet.{uNP}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op
      (SSet.yonedaEquiv (𝟙 Δ[1])) = SSet.stdSimplex.obj₀Equiv.symm j :=
    SSet.stdSimplex.ext _ _ fun k => by fin_cases k; rfl
  rw [← e, NatTrans.naturality_apply]
  rfl

/-- An edge `p ≤ p'` of the nerve of a preorder is Cartesian for a map `q` to `Δ[m]` given on
vertices by `qv`, when every `r ≤ p'` with `qv r ≤ qv p` lies below `p`. -/
theorem isCartesianEdge_nerve {P : Type uNP} [Preorder P] {m : ℕ} (q : nerve P ⟶ Δ[m])
    (qv : P → Fin (m + 1)) (hq : ∀ c : (nerve P) _⦋0⦌, q.app _ c 0 = qv (c.obj 0))
    (e : (nerve P) _⦋1⦌) (he : ∀ r, r ≤ e.obj 1 → qv r ≤ qv (e.obj 0) → r ≤ e.obj 0) :
    IsCartesianEdge q e := by
  intro n σ τ hσ sq
  have hτ : ∀ j, qv (hornVertexN σ j) =
      τ.app _ (Λ[n + 2, Fin.last (n + 2)].ι.app _
        (horn.const n (Fin.last (n + 2)) j (op ⦋0⦌))) 0 := fun j => by
    rw [hornVertexN, ← hq]
    exact congrArg (fun φ => φ.app _ (horn.const n (Fin.last (n + 2)) j (op ⦋0⦌)) 0) sq.w
  obtain ⟨l, hl⟩ := exists_fill_nerve σ (fun j j' hjj' => by
    by_cases H : ({Fin.last (n + 2), j, j'} : Finset (Fin (n + 3))).card ≤ n + 2
    · exact hornVertexN_le σ j j' hjj' H
    · have hc : ({Fin.last (n + 2), j, j'} : Finset (Fin (n + 3))).card ≤ 3 :=
        Finset.card_le_three
      obtain rfl : n = 0 := by omega
      have hj : j = 0 ∧ j' = 1 := by
        revert H hjj'
        revert j j'
        decide
      obtain ⟨rfl, rfl⟩ := hj
      obtain ⟨h₀, h₁⟩ := hornVertexN_edge σ 1 2 (by decide) (by decide)
      have h₀' : e.obj 0 = hornVertexN σ 1 := by rw [← hσ]; exact h₀
      have h₁' : e.obj 1 = hornVertexN σ 2 := by rw [← hσ]; exact h₁
      rw [← h₀']
      refine he _ (h₁' ▸ hornVertexN_le σ 0 2 (Fin.zero_le _) (by decide)) ?_
      rw [h₀', hτ, hτ]
      have e₀ : Λ[0 + 2, Fin.last (0 + 2)].ι.app _ (horn.const 0 (Fin.last (0 + 2)) 0 (op ⦋0⦌)) =
          SSet.stdSimplex.obj₀Equiv.symm 0 :=
        SSet.stdSimplex.ext _ _ fun k => by fin_cases k; rfl
      have e₁ : Λ[0 + 2, Fin.last (0 + 2)].ι.app _ (horn.const 0 (Fin.last (0 + 2)) 1 (op ⦋0⦌)) =
          SSet.stdSimplex.obj₀Equiv.symm 1 :=
        SSet.stdSimplex.ext _ _ fun k => by fin_cases k; rfl
      rw [e₀, e₁]
      exact stdSimplex_vertex_mono τ (show (0 : Fin 3) ≤ 1 by decide))
  refine ⟨⟨{ l := l, fac_left := hl, fac_right := ?_ }⟩⟩
  refine nerveMapToSimplex_ext fun w => ?_
  rw [← horn_ι_const (Fin.last (n + 2)) w]
  have := congrArg (fun φ => φ.app _ (horn.const _ (Fin.last (n + 2)) (w 0) (op ⦋0⦌))) sq.w
  rw [← hl] at this
  exact this

end NervePoset

namespace NatModel

open Collage NervePoset

/-- The collage of the Galois connection `dbl ⊣ hlv` on `ℕ`: the fiber over `0` is a copy
`src a` of `ℕ`, the fiber over `1` a copy `tgt b`, and `src a ≤ tgt b` iff `2 a ≤ b` iff
`a ≤ b / 2`. -/
inductive NatCollage : Type where
  /-- The vertex `a` of the fiber over `0`. -/
  | src (a : ℕ)
  /-- The vertex `b` of the fiber over `1`. -/
  | tgt (b : ℕ)

/-- The order of the collage `NatCollage`. -/
def NatCollage.Le (p p' : NatCollage) : Prop :=
  p.casesOn (fun a => p'.casesOn (fun a' => a ≤ a') (fun b => dbl a ≤ b))
    (fun b => p'.casesOn (fun _ => False) (fun b' => b ≤ b'))

/-- The order of the collage `NatCollage`. -/
scoped instance : Preorder NatCollage where
  le := NatCollage.Le
  le_refl p := by cases p <;> exact le_rfl
  le_trans p p' p'' h h' := by
    rcases p with a | b <;> rcases p' with a' | b' <;> rcases p'' with a'' | b'' <;>
      simp only [NatCollage.Le] at h h' ⊢
    · exact h.trans h'
    · exact (Nat.mul_le_mul_left 2 h).trans h'
    · exact h.trans h'
    · exact h.trans h'

/-- The projection of the collage to `{0 ≤ 1}`. -/
def side (c : NatCollage) : ULift.{0} (Fin 2) :=
  c.casesOn (fun _ => ⟨0⟩) (fun _ => ⟨1⟩)

/-- The projection of the collage is monotone. -/
theorem monotone_side : Monotone side := by
  rintro (a | b) (a' | b') h <;>
    first | (exact le_rfl) | (exact (show (0 : Fin 2) ≤ 1 by decide)) | exact h.elim

/-- The fibration `q : N(collage) ⟶ Δ[1]` of the Galois connection `dbl ⊣ hlv`. -/
noncomputable def q : nerve NatCollage ⟶ Δ[1] :=
  nerveMap monotone_side.functor ≫ (SSet.stdSimplex.isoNerve.{0} 1).inv

/-- The projection of the collage is an inner fibration. -/
theorem innerFibration_q : InnerFibration q := innerFibration_to_stdSimplex q

/-- In the collage, `src a ≤ tgt b` iff `a ≤ b / 2`: the Galois connection read off the
collage. -/
theorem src_le_tgt_iff (a b : ℕ) :
    NatCollage.src a ≤ NatCollage.tgt b ↔ a ≤ hlv b :=
  gc_dbl_hlv a b

/-- In the collage nothing of the fiber over `1` lies below the fiber over `0`. -/
theorem not_tgt_le_src (a b : ℕ) : ¬ NatCollage.tgt b ≤ NatCollage.src a :=
  fun h => h

/-- The vertex `k` of `Δ[1]`. -/
noncomputable abbrev vtx (k : Fin 2) : (Δ[1] : SSet.{0}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm k

/-- The nondegenerate edge `f : 0 ⟶ 1` of `Δ[1]`. -/
noncomputable def edge01 : Edge (vtx 0) (vtx 1) :=
  Edge.mk (SSet.stdSimplex.edge 1 0 1 (Fin.zero_le _))
    (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl)
    (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl)

/-- On a vertex of the collage nerve, `q` is the side of the vertex. -/
theorem q_app_vertex (c : (nerve NatCollage) _⦋0⦌) (i : Fin 1) :
    q.app _ c i = (side (c.obj i)).down := rfl

/-- The pushforward on the total space: `src a ↦ tgt (2 a)`, `tgt b ↦ tgt b`. -/
def pushMap (c : NatCollage) : NatCollage :=
  c.casesOn (fun a => .tgt (dbl a)) .tgt

/-- The pullback on the total space: `tgt b ↦ src (b / 2)`, `src a ↦ src a`. -/
def pullMap (c : NatCollage) : NatCollage :=
  c.casesOn .src (fun b => .src (hlv b))

/-- The pushforward on the total space is monotone. -/
theorem monotone_pushMap : Monotone pushMap := by
  rintro (a | b) (a' | b') h
  · exact Nat.mul_le_mul_left 2 h
  · exact h
  · exact h.elim
  · exact h

/-- The pullback on the total space is monotone. -/
theorem monotone_pullMap : Monotone pullMap := by
  rintro (a | b) (a' | b') h
  · exact h
  · exact (gc_dbl_hlv a b').1 h
  · exact h.elim
  · exact Nat.div_le_div_right h

/-- The pushforward on the total space lands in the fiber over `1`. -/
theorem pushMap_over {K : SSet.{0}} (g : K ⟶ nerve NatCollage) :
    g ≫ nerveMap monotone_pushMap.functor ≫ q = const (vtx 1) := by
  refine nerveMapToSimplex_ext fun v => SSet.stdSimplex.ext _ _ fun i => ?_
  fin_cases i
  change (side (pushMap ((g.app _ v).obj 0))).down = 1
  cases (g.app _ v).obj 0 <;> rfl

/-- The pullback on the total space lands in the fiber over `0`. -/
theorem pullMap_over {K : SSet.{0}} (g : K ⟶ nerve NatCollage) :
    g ≫ nerveMap monotone_pullMap.functor ≫ q = const (vtx 0) := by
  refine nerveMapToSimplex_ext fun v => SSet.stdSimplex.ext _ _ fun i => ?_
  fin_cases i
  change (side (pullMap ((g.app _ v).obj 0))).down = 0
  cases (g.app _ v).obj 0 <;> rfl

/-- The pushforward `f_! : C_0 ⟶ C_1`, doubling, as a map of fibers. -/
noncomputable def push : fiber q (vtx 0) ⟶ fiber q (vtx 1) :=
  pullback.lift (pullback.fst _ _ ≫ nerveMap monotone_pushMap.functor)
    (pullback.snd _ _) (by rw [Category.assoc, pushMap_over]; rfl)

/-- The pullback `f^* : C_1 ⟶ C_0`, halving, as a map of fibers. -/
noncomputable def pull : fiber q (vtx 1) ⟶ fiber q (vtx 0) :=
  pullback.lift (pullback.fst _ _ ≫ nerveMap monotone_pullMap.functor)
    (pullback.snd _ _) (by rw [Category.assoc, pullMap_over]; rfl)

/-- A vertex of the fiber over `k` is a point of the collage on side `k`. -/
theorem side_fiber_vertex (k : Fin 2) (v : (fiber q (vtx k)) _⦋0⦌) :
    (side (((pullback.fst q (const (vtx k))).app _ v).obj 0)).down = k := by
  have := congrArg (fun φ => (φ.app _ v : (Δ[1] : SSet.{0}) _⦋0⦌) 0)
    (pullback.condition (f := q) (g := const (X := Δ[0]) (vtx k)))
  exact this

/-- Halving after doubling is the identity of the fiber over `0`, on the nose: the unit of
`f_! ⊣ f^*` is an identity. -/
theorem push_pull : push ≫ pull = 𝟙 _ := by
  refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [Category.assoc, pull, pullback.lift_fst, ← Category.assoc, push, pullback.lift_fst,
    Category.id_comp]
  refine nerve_hom_ext fun v => ?_
  have h := side_fiber_vertex 0 v
  change pullMap (pushMap (((pullback.fst q (const (X := Δ[0]) (vtx 0))).app _ v).obj 0)) =
    ((pullback.fst q (const (X := Δ[0]) (vtx 0))).app _ v).obj 0
  revert h
  cases ((pullback.fst q (const (X := Δ[0]) (vtx 0))).app _ v).obj 0 with
  | src a => intro _; exact congrArg NatCollage.src (hlv_dbl a)
  | tgt b => intro h; exact absurd h (by change (1 : Fin 2) ≠ 0; decide)

/-- The vertex `tgt b` of the fiber over `1`. -/
noncomputable def tgtVertex (b : ℕ) : (fiber q (vtx 1)) _⦋0⦌ :=
  yonedaEquiv (pullback.lift (yonedaEquiv.symm (ComposableArrows.mk₀ (NatCollage.tgt b)))
    (𝟙 Δ[0]) (nerveMapToSimplex_ext fun _ => SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl))

/-- The vertex `tgtVertex b` is `tgt b` in the collage. -/
theorem fst_tgtVertex (b : ℕ) :
    ((pullback.fst q (const (X := Δ[0]) (vtx 1))).app _ (tgtVertex b)).obj 0 =
      NatCollage.tgt b := by
  rw [tgtVertex, ← yonedaEquiv_comp, pullback.lift_fst]
  erw [Equiv.apply_symm_apply]
  rfl

/-- Doubling after halving is not the identity of the fiber over `1`: it sends `tgt 1` to
`tgt 0`, so the counit of `f_! ⊣ f^*` is not an identity. -/
theorem pull_push_ne : pull ≫ push ≠ 𝟙 _ := by
  intro h
  have := congrArg
    (fun φ => ((φ ≫ pullback.fst q (const (X := Δ[0]) (vtx 1))).app _ (tgtVertex 1)).obj 0) h
  rw [Category.assoc, push, pullback.lift_fst, ← Category.assoc, pull, pullback.lift_fst,
    Category.id_comp] at this
  change pushMap (pullMap (((pullback.fst q (const (X := Δ[0]) (vtx 1))).app _
    (tgtVertex 1)).obj 0)) = ((pullback.fst q (const (X := Δ[0]) (vtx 1))).app _
    (tgtVertex 1)).obj 0 at this
  rw [fst_tgtVertex] at this
  exact dbl_hlv_one (NatCollage.tgt.inj this)

/-- Every point of the collage lies below its pushforward. -/
theorem le_pushMap (c : NatCollage) : c ≤ pushMap c := by
  cases c with
  | src a => exact le_refl (dbl a)
  | tgt b => exact le_refl b

/-- The vertex function of the coCartesian transport: `(c, 0) ↦ c`, `(c, 1) ↦ pushMap c`. -/
def pushVal (t : Fin 2) (c : NatCollage) : NatCollage := if t = 0 then c else pushMap c

/-- The vertex function of the coCartesian transport is monotone in both variables. -/
theorem pushVal_le {t t' : Fin 2} {c c' : NatCollage} (ht : t ≤ t') (hc : c ≤ c') :
    pushVal t c ≤ pushVal t' c' := by
  unfold pushVal
  split_ifs with h h' h'
  · exact hc
  · exact hc.trans (le_pushMap c')
  · exact absurd (h' ▸ ht) (by omega)
  · exact monotone_pushMap hc

/-- The coCartesian transport `C_0 × Δ¹ ⟶ C` from the inclusion of the fiber to doubling. -/
noncomputable def pushHomotopy : fiber q (vtx 0) ⊗ Δ[1] ⟶ nerve NatCollage :=
  toNerve _ (fun w => pushVal ((snd _ _ : fiber q (vtx 0) ⊗ Δ[1] ⟶ Δ[1]).app _ w 0)
      (((fst _ _ ≫ pullback.fst q (const (X := Δ[0]) (vtx 0))).app _ w).obj 0))
    fun e => pushVal_le (stdSimplex_vertex_le _ e) (nerve_vertex_le _ e)

/-- At time `0` the coCartesian transport is the inclusion of the fiber over `0`. -/
theorem pushHomotopy_zero :
    lift (𝟙 _) (const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ pushHomotopy =
      pullback.fst q (const (X := Δ[0]) (vtx 0)) := by
  refine nerve_hom_ext fun v => ?_
  change (pushHomotopy.app _ ((lift (𝟙 _) (const (SSet.stdSimplex.obj₀Equiv.symm 0))).app _ v)).obj
    0 = _
  rw [pushHomotopy, toNerve_vertex]
  rfl

/-- At time `1` the coCartesian transport is doubling followed by the inclusion. -/
theorem pushHomotopy_one :
    lift (𝟙 _) (const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ pushHomotopy =
      push ≫ pullback.fst q (const (X := Δ[0]) (vtx 1)) := by
  rw [push, pullback.lift_fst]
  refine nerve_hom_ext fun v => ?_
  change (pushHomotopy.app _ ((lift (𝟙 _) (const (SSet.stdSimplex.obj₀Equiv.symm 1))).app _ v)).obj
    0 = _
  rw [pushHomotopy, toNerve_vertex]
  rfl

/-- The edge `f : 0 ⟶ 1`, as a map `Δ[1] ⟶ Δ[1]`, is the identity. -/
theorem edge01_eq_id : SSet.yonedaEquiv.symm edge01.edge = 𝟙 Δ[1] :=
  nerveMapToSimplex_ext fun x => by
    obtain ⟨k, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective x
    fin_cases k <;> exact SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl

/-- The coCartesian transport lies over the edge `f : 0 ⟶ 1`. -/
theorem pushHomotopy_over :
    pushHomotopy ≫ q = snd _ _ ≫ SSet.yonedaEquiv.symm edge01.edge := by
  rw [edge01_eq_id, Category.comp_id]
  refine nerveMapToSimplex_ext fun w => SSet.stdSimplex.ext _ _ fun i => ?_
  fin_cases i
  have h := side_fiber_vertex 0 ((fst _ _ : fiber q (vtx 0) ⊗ Δ[1] ⟶ _).app _ w)
  change (side ((pushHomotopy.app _ w).obj 0)).down =
    ((snd _ _ : fiber q (vtx 0) ⊗ Δ[1] ⟶ Δ[1]).app _ w) 0
  rw [pushHomotopy, toNerve_vertex]
  generalize ((snd _ _ : fiber q (vtx 0) ⊗ Δ[1] ⟶ Δ[1]).app _ w) 0 = t
  revert h
  change (side (((fst _ _ ≫ pullback.fst q (const (X := Δ[0]) (vtx 0))).app _ w).obj 0)).down =
    0 → _
  cases ((fst _ _ ≫ pullback.fst q (const (X := Δ[0]) (vtx 0))).app _ w).obj 0 with
  | src a => intro _; fin_cases t <;> rfl
  | tgt b => intro h; exact absurd h (by change (1 : Fin 2) ≠ 0; decide)

/-- The edges `c ⟶ pushMap c` of the transport are coCartesian: an `r ≥ src a` over `1` is some
`tgt b` with `2 a ≤ b`, hence above `tgt (2 a)`. -/
theorem pushHomotopy_cocartesian (c : (fiber q (vtx 0)) _⦋0⦌) :
    IsCocartesianEdge q (SSet.yonedaEquiv (lift (const c) (𝟙 Δ[1]) ≫ pushHomotopy)) := by
  have h := side_fiber_vertex 0 c
  refine isCocartesianEdge_nerve q (fun p => (side p).down) (fun _ => rfl) _ ?_
  have e0 : (SSet.yonedaEquiv (lift (const c) (𝟙 Δ[1]) ≫ pushHomotopy)).obj 0 =
      ((pullback.fst q (const (X := Δ[0]) (vtx 0))).app _ c).obj 0 := by
    rw [yonedaEquiv_obj, NatTrans.comp_app, ConcreteCategory.comp_apply, pushHomotopy,
      toNerve_vertex]
    change pushVal 0 (((pullback.fst q (const (X := Δ[0]) (vtx 0))).app _
      ((fiber q (vtx 0)).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op c)).obj 0) = _
    rw [NatTrans.naturality_apply]
    rfl
  have e1 : (SSet.yonedaEquiv (lift (const c) (𝟙 Δ[1]) ≫ pushHomotopy)).obj 1 =
      pushMap (((pullback.fst q (const (X := Δ[0]) (vtx 0))).app _ c).obj 0) := by
    rw [yonedaEquiv_obj, NatTrans.comp_app, ConcreteCategory.comp_apply, pushHomotopy,
      toNerve_vertex]
    change pushVal 1 (((pullback.fst q (const (X := Δ[0]) (vtx 0))).app _
      ((fiber q (vtx 0)).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op c)).obj 0) = _
    rw [NatTrans.naturality_apply]
    rfl
  rw [e0, e1]
  revert h
  cases ((pullback.fst q (const (X := Δ[0]) (vtx 0))).app _ c).obj 0 with
  | src a =>
    intro _ r h1 h2
    cases r with
    | src a' => exact absurd h2 (by change ¬ (1 : Fin 2) ≤ 0; decide)
    | tgt b => exact h1
  | tgt b => intro h; exact absurd h (by change (1 : Fin 2) ≠ 0; decide)

/-- Every point of the collage lies above its pullback: `2 (b / 2) ≤ b`. -/
theorem pullMap_le (d : NatCollage) : pullMap d ≤ d := by
  cases d with
  | src a => exact le_refl a
  | tgt b => exact (gc_dbl_hlv (hlv b) b).2 le_rfl

/-- The vertex function of the Cartesian transport: `(d, 0) ↦ pullMap d`, `(d, 1) ↦ d`. -/
def pullVal (t : Fin 2) (d : NatCollage) : NatCollage := if t = 0 then pullMap d else d

/-- The vertex function of the Cartesian transport is monotone in both variables. -/
theorem pullVal_le {t t' : Fin 2} {d d' : NatCollage} (ht : t ≤ t') (hd : d ≤ d') :
    pullVal t d ≤ pullVal t' d' := by
  unfold pullVal
  split_ifs with h h' h'
  · exact monotone_pullMap hd
  · exact (pullMap_le d).trans hd
  · exact absurd (h' ▸ ht) (by omega)
  · exact hd

/-- The Cartesian transport `C_1 × Δ¹ ⟶ C` from halving to the inclusion of the fiber. -/
noncomputable def pullHomotopy : fiber q (vtx 1) ⊗ Δ[1] ⟶ nerve NatCollage :=
  toNerve _ (fun w => pullVal ((snd _ _ : fiber q (vtx 1) ⊗ Δ[1] ⟶ Δ[1]).app _ w 0)
      (((fst _ _ ≫ pullback.fst q (const (X := Δ[0]) (vtx 1))).app _ w).obj 0))
    fun e => pullVal_le (stdSimplex_vertex_le _ e) (nerve_vertex_le _ e)

/-- At time `0` the Cartesian transport is halving followed by the inclusion. -/
theorem pullHomotopy_zero :
    lift (𝟙 _) (const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ pullHomotopy =
      pull ≫ pullback.fst q (const (X := Δ[0]) (vtx 0)) := by
  rw [pull, pullback.lift_fst]
  refine nerve_hom_ext fun v => ?_
  change (pullHomotopy.app _ ((lift (𝟙 _) (const (SSet.stdSimplex.obj₀Equiv.symm 0))).app _ v)).obj
    0 = _
  rw [pullHomotopy, toNerve_vertex]
  rfl

/-- At time `1` the Cartesian transport is the inclusion of the fiber over `1`. -/
theorem pullHomotopy_one :
    lift (𝟙 _) (const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ pullHomotopy =
      pullback.fst q (const (X := Δ[0]) (vtx 1)) := by
  refine nerve_hom_ext fun v => ?_
  change (pullHomotopy.app _ ((lift (𝟙 _) (const (SSet.stdSimplex.obj₀Equiv.symm 1))).app _ v)).obj
    0 = _
  rw [pullHomotopy, toNerve_vertex]
  rfl

/-- The Cartesian transport lies over the edge `f : 0 ⟶ 1`. -/
theorem pullHomotopy_over :
    pullHomotopy ≫ q = snd _ _ ≫ SSet.yonedaEquiv.symm edge01.edge := by
  rw [edge01_eq_id, Category.comp_id]
  refine nerveMapToSimplex_ext fun w => SSet.stdSimplex.ext _ _ fun i => ?_
  fin_cases i
  have h := side_fiber_vertex 1 ((fst _ _ : fiber q (vtx 1) ⊗ Δ[1] ⟶ _).app _ w)
  change (side ((pullHomotopy.app _ w).obj 0)).down =
    ((snd _ _ : fiber q (vtx 1) ⊗ Δ[1] ⟶ Δ[1]).app _ w) 0
  rw [pullHomotopy, toNerve_vertex]
  generalize ((snd _ _ : fiber q (vtx 1) ⊗ Δ[1] ⟶ Δ[1]).app _ w) 0 = t
  revert h
  change (side (((fst _ _ ≫ pullback.fst q (const (X := Δ[0]) (vtx 1))).app _ w).obj 0)).down =
    1 → _
  cases ((fst _ _ ≫ pullback.fst q (const (X := Δ[0]) (vtx 1))).app _ w).obj 0 with
  | src a => intro h; exact absurd h (by change (0 : Fin 2) ≠ 1; decide)
  | tgt b => intro _; fin_cases t <;> rfl

/-- The edges `pullMap d ⟶ d` of the transport are Cartesian: an `r ≤ tgt b` over `0` is some
`src a` with `2 a ≤ b`, hence below `src (b / 2)`. -/
theorem pullHomotopy_cartesian (d : (fiber q (vtx 1)) _⦋0⦌) :
    IsCartesianEdge q (SSet.yonedaEquiv (lift (const d) (𝟙 Δ[1]) ≫ pullHomotopy)) := by
  have h := side_fiber_vertex 1 d
  refine isCartesianEdge_nerve q (fun p => (side p).down) (fun _ => rfl) _ ?_
  have e0 : (SSet.yonedaEquiv (lift (const d) (𝟙 Δ[1]) ≫ pullHomotopy)).obj 0 =
      pullMap (((pullback.fst q (const (X := Δ[0]) (vtx 1))).app _ d).obj 0) := by
    rw [yonedaEquiv_obj, NatTrans.comp_app, ConcreteCategory.comp_apply, pullHomotopy,
      toNerve_vertex]
    change pullVal 0 (((pullback.fst q (const (X := Δ[0]) (vtx 1))).app _
      ((fiber q (vtx 1)).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op d)).obj 0) = _
    rw [NatTrans.naturality_apply]
    rfl
  have e1 : (SSet.yonedaEquiv (lift (const d) (𝟙 Δ[1]) ≫ pullHomotopy)).obj 1 =
      ((pullback.fst q (const (X := Δ[0]) (vtx 1))).app _ d).obj 0 := by
    rw [yonedaEquiv_obj, NatTrans.comp_app, ConcreteCategory.comp_apply, pullHomotopy,
      toNerve_vertex]
    change pullVal 1 (((pullback.fst q (const (X := Δ[0]) (vtx 1))).app _
      ((fiber q (vtx 1)).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op d)).obj 0) = _
    rw [NatTrans.naturality_apply]
    rfl
  rw [e0, e1]
  revert h
  cases ((pullback.fst q (const (X := Δ[0]) (vtx 1))).app _ d).obj 0 with
  | src a => intro h; exact absurd h (by change (0 : Fin 2) ≠ 1; decide)
  | tgt b =>
    intro _ r h1 h2
    cases r with
    | src a => exact (gc_dbl_hlv a b).1 h1
    | tgt b' => exact absurd h2 (by change ¬ (1 : Fin 2) ≤ 0; decide)

/-- The chain of points of the collage under a simplex of a fiber. -/
noncomputable abbrev fstS {k : Fin 2} {n : ℕ} (x : (fiber q (vtx k)) _⦋n⦌) :
    ComposableArrows NatCollage n :=
  (pullback.fst q (const (X := Δ[0]) (vtx k))).app _ x

/-- Simplices of a fiber are determined by their chains in the collage. -/
theorem fiber_ext {k : Fin 2} {n : ℕ} {x y : (fiber q (vtx k)) _⦋n⦌}
    (h : fstS x = fstS y) : x = y := by
  apply yonedaEquiv.symm.injective
  refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp]
  exact congrArg _ h

/-- Simplices of a fiber are determined by their vertices in the collage. -/
theorem fiber_ext' {k : Fin 2} {n : ℕ} {x y : (fiber q (vtx k)) _⦋n⦌}
    (h : ∀ j, (fstS (vertex _ x j)).obj 0 = (fstS (vertex _ y j)).obj 0) : x = y := by
  refine fiber_ext (ComposableArrows.ext (fun j => ?_) (fun _ _ => Subsingleton.elim _ _))
  have hx := NatTrans.naturality_apply (pullback.fst q (const (X := Δ[0]) (vtx k)))
    (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op x
  have hy := NatTrans.naturality_apply (pullback.fst q (const (X := Δ[0]) (vtx k)))
    (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op y
  have := h j
  simp only [fstS, vertex] at this
  rw [hx, hy] at this
  exact this

/-- The simplex of a fiber with a given monotone chain of points of the collage on its side. -/
noncomputable def mkSimplex (k : Fin 2) {n : ℕ} (c : Fin (n + 1) → NatCollage)
    (hc : Monotone c) (hk : ∀ j, (side (c j)).down = k) : (fiber q (vtx k)) _⦋n⦌ :=
  SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm hc.functor)
    (SSet.stdSimplex.isTerminalObj₀.from _)
    (nerveMapToSimplex_ext fun v => SSet.stdSimplex.ext _ _ fun i => by
      fin_cases i
      exact hk _))

/-- The chain of `mkSimplex`. -/
theorem fstS_mkSimplex (k : Fin 2) {n : ℕ} (c : Fin (n + 1) → NatCollage)
    (hc : Monotone c) (hk : ∀ j, (side (c j)).down = k) (j : Fin (n + 1)) :
    (fstS (mkSimplex k c hc hk)).obj j = c j := by
  rw [fstS, mkSimplex, ← SSet.yonedaEquiv_comp, pullback.lift_fst]
  erw [Equiv.apply_symm_apply]
  rfl

/-- The simplicial mapping space from `A` to the fiber over `k`. -/
noncomputable abbrev Map (A : SSet.{0}) (k : Fin 2) : SSet.{0} :=
  EnrichedCategory.Hom (V := SSet.{0}) A (fiber q (vtx k))

/-- The components of a simplex of a mapping space. -/
noncomputable abbrev sapp {A : SSet.{0}} {k : Fin 2} {n : ℕ} (s : (Map A k) _⦋n⦌) (m : ℕ)
    (f : ⦋m⦌ ⟶ ⦋n⦌)
    (x : A _⦋m⦌) : (fiber q (vtx k)) _⦋m⦌ :=
  Functor.HomObj.app (A := coyoneda.obj (op (op ⦋n⦌))) s (op ⦋m⦌) f.op x

/-- The point of the collage of an `n`-simplex of a mapping space at a vertex `a` of the source
and a time `i`. -/
noncomputable def val {A : SSet.{0}} {k : Fin 2} {n : ℕ} (s : (Map A k) _⦋n⦌) (a : A _⦋0⦌)
    (i : Fin (n + 1)) : NatCollage :=
  (fstS (sapp s 0 (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) a)).obj 0

/-- The vertices of a simplex `s.app f x` in the fiber are values of `s`. -/
theorem fstS_app_vertex {A : SSet.{0}} {k : Fin 2} {n m : ℕ} (s : (Map A k) _⦋n⦌)
    (f : ⦋m⦌ ⟶ ⦋n⦌) (x : A _⦋m⦌) (j : Fin (m + 1)) :
    (fstS (vertex _ (sapp s m f x) j)).obj 0 =
      val s (vertex _ x j) (f.toOrderHom j) := by
  have h := congrArg (fun φ => φ x)
    ((Functor.HomObj.naturality (A := coyoneda.obj (op (op ⦋n⦌))) s)
      (SimplexCategory.const ⦋0⦌ ⦋m⦌ j).op f.op)
  have e : SimplexCategory.const ⦋0⦌ ⦋m⦌ j ≫ f = SimplexCategory.const ⦋0⦌ ⦋n⦌ (f.toOrderHom j) :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by fin_cases i; rfl))
  have h2 : vertex _ (sapp s m f x) j =
      sapp s 0 (SimplexCategory.const ⦋0⦌ ⦋n⦌ (f.toOrderHom j)) (vertex _ x j) := by
    rw [← e]
    exact h.symm
  rw [h2]
  rfl

/-- Simplices of a mapping space into a fiber are determined by their values. -/
theorem map_ext {A : SSet.{0}} {k : Fin 2} {n : ℕ} {s t : (Map A k) _⦋n⦌}
    (h : ∀ a i, val s a i = val t a i) : s = t := by
  refine Functor.functorHom_ext fun Y f => ?_
  induction Y using Opposite.rec with | _ Y => ?_
  induction Y using SimplexCategory.rec with | _ m => ?_
  refine ConcreteCategory.hom_ext _ _ fun x => ?_
  change sapp s m f.unop x = sapp t m f.unop x
  refine fiber_ext' fun j => ?_
  have hs := fstS_app_vertex s f.unop x j
  have ht := fstS_app_vertex t f.unop x j
  simp only at hs ht
  rw [hs, ht, h]

/-- The values of a face or degeneracy of a simplex of a mapping space. -/
theorem val_map {A : SSet.{0}} {k : Fin 2} {n m : ℕ} (s : (Map A k) _⦋n⦌) (g : ⦋m⦌ ⟶ ⦋n⦌)
    (a : A _⦋0⦌) (i : Fin (m + 1)) :
    val ((Map A k).map g.op s) a i = val s a (g.toOrderHom i) := by
  have e : SimplexCategory.const ⦋0⦌ ⦋m⦌ i ≫ g = SimplexCategory.const ⦋0⦌ ⦋n⦌ (g.toOrderHom i) :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by fin_cases i; rfl))
  change (fstS (sapp s 0 (SimplexCategory.const ⦋0⦌ ⦋m⦌ i ≫ g) a)).obj 0 = _
  rw [e]
  rfl

/-- The vertex of a chain of the collage is the point of the vertex of the simplex. -/
theorem fstS_vertex {k : Fin 2} {n : ℕ} (y : (fiber q (vtx k)) _⦋n⦌) (j : Fin (n + 1)) :
    (fstS (vertex _ y j)).obj 0 = (fstS y).obj j := by
  have h := NatTrans.naturality_apply (pullback.fst q (const (X := Δ[0]) (vtx k)))
    (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op y
  simp only [fstS, vertex]
  rw [h]
  rfl

/-- The vertex `0` of a vertex is itself. -/
theorem vertex_zero (K : SSet.{0}) (a : K _⦋0⦌) : vertex K a 0 = a := by
  have : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by fin_cases i; rfl))
  rw [vertex, this, op_id, Functor.map_id_apply]

/-- The source of an edge is its vertex `0`. -/
theorem vertex_edge_zero (K : SSet.{0}) (e : K _⦋1⦌) : vertex K e 0 = K.δ 1 e := by
  have : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1 :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by fin_cases i; rfl))
  rw [vertex, this]
  rfl

/-- The target of an edge is its vertex `1`. -/
theorem vertex_edge_one (K : SSet.{0}) (e : K _⦋1⦌) : vertex K e 1 = K.δ 0 e := by
  have : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ 0 :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by fin_cases i; rfl))
  rw [vertex, this]
  rfl

/-- The values of a simplex of a mapping space increase along edges and times. -/
theorem val_le {A : SSet.{0}} {k : Fin 2} {n : ℕ} (s : (Map A k) _⦋n⦌) (e : A _⦋1⦌)
    {i j : Fin (n + 1)} (hij : i ≤ j) : val s (A.δ 1 e) i ≤ val s (A.δ 0 e) j := by
  have h0 := fstS_app_vertex s (SimplexCategory.mkOfLe i j hij) e 0
  have h1 := fstS_app_vertex s (SimplexCategory.mkOfLe i j hij) e 1
  rw [fstS_vertex, vertex_edge_zero] at h0
  rw [fstS_vertex, vertex_edge_one] at h1
  have := ((fstS (sapp s 1 (SimplexCategory.mkOfLe i j hij) e)).map
    (homOfLE (show (0 : Fin 2) ≤ 1 by decide))).le
  rw [h0, h1] at this
  exact this

/-- The `n`-simplex of a mapping space into the fiber over `k` with given values, which must
increase along edges and times. -/
noncomputable def mkMap {A : SSet.{0}} (k : Fin 2) (n : ℕ)
    (v : A _⦋0⦌ → Fin (n + 1) → NatCollage)
    (hv : ∀ (e : A _⦋1⦌) (i j : Fin (n + 1)), i ≤ j → v (A.δ 1 e) i ≤ v (A.δ 0 e) j)
    (hk : ∀ a i, (side (v a i)).down = k) : (Map A k) _⦋n⦌ :=
  (⟨fun Y f => TypeCat.ofHom fun (x : A _⦋Y.unop.len⦌) =>
      mkSimplex k (fun j => v (vertex _ x j) (f.unop.toOrderHom j))
        (fun j j' hjj' => by
          have := hv (edgeOf _ x j j' hjj') _ _ (f.unop.toOrderHom.monotone hjj')
          rwa [edgeOf_zero, edgeOf_one] at this)
        (fun j => hk _ _),
    fun {Y Y'} g f => by
      refine ConcreteCategory.hom_ext _ _ fun x => fiber_ext' fun j => ?_
      rw [fstS_vertex, fstS_vertex, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
      erw [fstS_mkSimplex, vertex_map]
      conv_rhs => rw [← fstS_vertex]
      erw [vertex_map, fstS_vertex, fstS_mkSimplex]
      rfl
      all_goals exact fun _ => hk _ _⟩ :
    Functor.HomObj A (fiber q (vtx k)) (coyoneda.obj (op (op ⦋n⦌))))

/-- The values of `mkMap`. -/
theorem val_mkMap {A : SSet.{0}} (k : Fin 2) (n : ℕ) (v : A _⦋0⦌ → Fin (n + 1) → NatCollage)
    (hv : ∀ (e : A _⦋1⦌) (i j : Fin (n + 1)), i ≤ j → v (A.δ 1 e) i ≤ v (A.δ 0 e) j)
    (hk : ∀ a i, (side (v a i)).down = k) (a : A _⦋0⦌) (i : Fin (n + 1)) :
    val (mkMap k n v hv hk) a i = v a i := by
  simp only [val]
  erw [fstS_mkSimplex, vertex_zero]
  · rfl
  · exact fun _ => hk _ _

/-- The values of a simplex of a mapping space into the fiber over `k` lie on side `k`. -/
theorem side_val {A : SSet.{0}} {k : Fin 2} {n : ℕ} (s : (Map A k) _⦋n⦌) (a : A _⦋0⦌)
    (i : Fin (n + 1)) : (side (val s a i)).down = k :=
  side_fiber_vertex k _

/-- The values of a simplex of a mapping space increase with time. -/
theorem val_le_self {A : SSet.{0}} {k : Fin 2} {n : ℕ} (s : (Map A k) _⦋n⦌) (a : A _⦋0⦌)
    {i j : Fin (n + 1)} (hij : i ≤ j) : val s a i ≤ val s a j := by
  have := val_le s (A.σ 0 a) hij
  simp only [SimplicialObject.δ, SimplicialObject.σ, ← Functor.map_comp_apply,
    ← op_comp] at this
  have h1 : SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.σ 0 = 𝟙 _ :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by fin_cases i; rfl))
  have h0 : SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.σ 0 = 𝟙 _ :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by fin_cases i; rfl))
  rw [h1, h0, op_id, Functor.map_id_apply] at this
  exact this

open SimplicialObject.Truncated

/-- Edges of the `2`-truncated mapping space with the same endpoints are equal. -/
theorem edge_eq {A : SSet.{0}} {k : Fin 2} {x y : ((truncation 2).obj (Map A k)) _⦋0⦌₂}
    (e e' : Truncated.Edge x y) : e = e' := by
  have hs (e : Truncated.Edge x y) (a : A _⦋0⦌) :
      val (k := k) (n := 1) e.edge a 0 = val (k := k) (n := 0) x a 0 := by
    have h := congrArg (fun s => val (k := k) (n := 0) s a 0) e.src_eq
    erw [val_map] at h
    exact h
  have ht (e : Truncated.Edge x y) (a : A _⦋0⦌) :
      val (k := k) (n := 1) e.edge a 1 = val (k := k) (n := 0) y a 0 := by
    have h := congrArg (fun s => val (k := k) (n := 0) s a 0) e.tgt_eq
    erw [val_map] at h
    exact h
  refine Truncated.Edge.ext (map_ext (n := 1) fun a i => ?_)
  fin_cases i
  · exact (hs e a).trans (hs e' a).symm
  · exact (ht e a).trans (ht e' a).symm

/-- Composable edges of the `2`-truncated mapping space have a composite. -/
theorem exists_compStruct {A : SSet.{0}} {k : Fin 2}
    {x y z : ((truncation 2).obj (Map A k)) _⦋0⦌₂} (e₁ : Truncated.Edge x y)
    (e₂ : Truncated.Edge y z) :
    ∃ e₃ : Truncated.Edge x z, Nonempty (Truncated.Edge.CompStruct e₁ e₂ e₃) := by
  let s₁ : (Map A k) _⦋1⦌ := e₁.edge
  let s₂ : (Map A k) _⦋1⦌ := e₂.edge
  have hy (a : A _⦋0⦌) : val s₁ a 1 = val s₂ a 0 := by
    have h₁ := congrArg (fun s => val (k := k) (n := 0) s a 0) e₁.tgt_eq
    have h₂ := congrArg (fun s => val (k := k) (n := 0) s a 0) e₂.src_eq
    erw [val_map] at h₁ h₂
    exact h₁.trans h₂.symm
  let v : A _⦋0⦌ → Fin 3 → NatCollage := fun a => ![val s₁ a 0, val s₁ a 1, val s₂ a 1]
  have hv : ∀ (e : A _⦋1⦌) (i j : Fin 3), i ≤ j → v (A.δ 1 e) i ≤ v (A.δ 0 e) j := by
    intro e i j hij
    fin_cases i <;> fin_cases j <;> simp [v] at hij ⊢
    · exact val_le s₁ e le_rfl
    · exact val_le s₁ e (by decide)
    · exact (val_le s₁ e (show (0 : Fin 2) ≤ 1 by decide)).trans
        ((hy _).le.trans (val_le_self s₂ _ (by decide)))
    · exact val_le s₁ e le_rfl
    · exact ((hy _).le.trans (val_le s₂ e (show (0 : Fin 2) ≤ 1 by decide)))
    · exact val_le s₂ e le_rfl
  have hk : ∀ a i, (side (v a i)).down = k := by
    intro a i
    fin_cases i <;> exact side_val _ _ _
  let s := mkMap k 2 v hv hk
  have hs (a : A _⦋0⦌) (i : Fin 3) : val s a i = v a i := val_mkMap k 2 v hv hk a i
  refine ⟨{ edge := ((Map A k).map (SimplexCategory.δ 1).op s : (Map A k) _⦋1⦌)
            src_eq := ?_
            tgt_eq := ?_ }, ⟨{ simplex := s, d₂ := ?_, d₀ := ?_, d₁ := rfl }⟩⟩
  · refine map_ext (n := 0) fun a i => ?_
    have h := congrArg (fun s => val (k := k) (n := 0) s a 0) e₁.src_eq
    erw [val_map] at h
    fin_cases i
    erw [val_map, val_map]
    exact (hs a 0).trans h
  · refine map_ext (n := 0) fun a i => ?_
    have h := congrArg (fun s => val (k := k) (n := 0) s a 0) e₂.tgt_eq
    erw [val_map] at h
    fin_cases i
    erw [val_map, val_map]
    exact (hs a 2).trans h
  · refine map_ext (n := 1) fun a i => ?_
    erw [val_map]
    fin_cases i
    · exact hs a 0
    · exact hs a 1
  · refine map_ext (n := 1) fun a i => ?_
    erw [val_map]
    fin_cases i
    · exact (hs a 1).trans (hy a)
    · exact hs a 2

/-- The homotopy category of a mapping space into a fiber is thin. -/
theorem thin {A : SSet.{0}} {k : Fin 2} {x y : ((truncation 2).obj (Map A k)).HomotopyCategory}
    (f g : x ⟶ y) : f = g := by
  let W : MorphismProperty ((truncation 2).obj (Map A k)).HomotopyCategory :=
    fun x y f => ∃ e : Truncated.Edge x.as.as y.as.as, f = Truncated.HomotopyCategory.homMk e
  have : W.IsMultiplicative :=
    { id_mem := fun x =>
        ⟨Truncated.Edge.id x.as.as, (Truncated.HomotopyCategory.homMk_id _).symm⟩
      comp_mem := by
        rintro _ _ _ _ _ ⟨e₁, rfl⟩ ⟨e₂, rfl⟩
        obtain ⟨e₃, ⟨h⟩⟩ := exists_compStruct e₁ e₂
        exact ⟨e₃, Truncated.HomotopyCategory.homMk_comp_homMk h⟩ }
  have hW : W = ⊤ := Truncated.HomotopyCategory.morphismProperty_eq_top fun e => ⟨e, rfl⟩
  obtain ⟨e, rfl⟩ : W f := hW ▸ trivial
  obtain ⟨e', rfl⟩ : W g := hW ▸ trivial
  rw [edge_eq e e']

attribute [local instance] innerFibration_q

/-- The hom-categories of the bicategory of quasi-categories. -/
local instance homCategoryQCatFiber (a b : SSet.QCat.{0}) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

/-- Two 2-cells of quasi-categories between maps into a fiber of `q` are equal. -/
theorem twoCell_eq {X : SSet.QCat.{0}} {k : Fin 2} {f g : X ⟶ fiberQCat q (vtx k)}
    (α β : f ⟶ g) : α = β :=
  CatEnrichedOrdinary.Hom.ext _ _ (thin _ _)

/-- The point of a vertex of the fiber over `1` after halving and doubling. -/
theorem pt_pull_push (d : (fiber q (vtx 1)) _⦋0⦌) :
    (fstS (push.app _ (pull.app _ d))).obj 0 = pushMap (pullMap ((fstS d).obj 0)) := by
  have h₁ : push ≫ pullback.fst _ _ = pullback.fst _ _ ≫ nerveMap monotone_pushMap.functor :=
    pullback.lift_fst _ _ _
  have h₂ : pull ≫ pullback.fst _ _ = pullback.fst _ _ ≫ nerveMap monotone_pullMap.functor :=
    pullback.lift_fst _ _ _
  have e₁ := congrArg (fun φ => ((φ.app _ (pull.app _ d) : ComposableArrows _ 0).obj 0)) h₁
  have e₂ := congrArg (fun φ => ((φ.app _ d : ComposableArrows _ 0).obj 0)) h₂
  simp only at e₁ e₂
  erw [e₁]
  change pushMap _ = _
  erw [e₂]
  rfl

/-- On the fiber over `1`, doubling after halving lies below the identity. -/
theorem pushMap_pullMap_le (c : NatCollage) (h : (side c).down = 1) : pushMap (pullMap c) ≤ c := by
  cases c with
  | src a => exact absurd h (by change (0 : Fin 2) ≠ 1; decide)
  | tgt b => exact Nat.mul_div_le b 2

/-- The pushforward `f_!`, doubling, as a 1-cell of quasi-categories. -/
noncomputable def pushQ : fiberQCat q (vtx 0) ⟶ fiberQCat q (vtx 1) := ObjectProperty.homMk push

/-- The pullback `f^*`, halving, as a 1-cell of quasi-categories. -/
noncomputable def pullQ : fiberQCat q (vtx 1) ⟶ fiberQCat q (vtx 0) := ObjectProperty.homMk pull

/-- Halving after doubling is the identity 1-cell. -/
theorem pushQ_pullQ : pushQ ≫ pullQ = 𝟙 _ := ObjectProperty.hom_ext _ push_pull

/-- The counit edge: the homotopy from doubling after halving to the identity of the fiber
over `1`, as an edge of the mapping space. -/
noncomputable def counitEdge :
    Truncated.Edge (X := (truncation 2).obj (Map (fiber q (vtx 1)) 1))
      (CatEnrichedOrdinary.homEquiv (pullQ ≫ pushQ)).as.as
      (CatEnrichedOrdinary.homEquiv (𝟙 (fiberQCat q (vtx 1)))).as.as where
  edge := mkMap (A := fiber q (vtx 1)) 1 1
    (fun d => ![pushMap (pullMap ((fstS d).obj 0)), (fstS d).obj 0])
    (by
      intro e i j hij
      have hle := nerve_vertex_le (pullback.fst q (const (X := Δ[0]) (vtx 1))) e
      have hs := side_fiber_vertex 1 ((fiber q (vtx 1)).δ 0 e)
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
      · exact monotone_pushMap (monotone_pullMap hle)
      · exact (monotone_pushMap (monotone_pullMap hle)).trans (pushMap_pullMap_le _ hs)
      · exact hle)
    (by
      intro d i
      fin_cases i
      · simp only
        cases pullMap ((fstS d).obj 0) <;> rfl
      · exact side_fiber_vertex 1 d)
  src_eq := by
    refine map_ext (n := 0) fun a i => ?_
    fin_cases i
    erw [val_map, val_mkMap]
    exact (pt_pull_push a).symm
  tgt_eq := by
    refine map_ext (n := 0) fun a i => ?_
    fin_cases i
    erw [val_map, val_mkMap]
    rfl

/-- The coCartesian transport is doubling followed by the Cartesian transport: on the fiber
over `0`, halving after doubling is the identity. -/
theorem pushHomotopy_eq_whisker : pushHomotopy = push ▷ Δ[1] ≫ pullHomotopy := by
  refine nerve_hom_ext fun w => ?_
  have hc := side_fiber_vertex 0 ((fst _ _ : fiber q (vtx 0) ⊗ Δ[1] ⟶ fiber q (vtx 0)).app _ w)
  change (pushHomotopy.app _ w).obj 0 = (pullHomotopy.app _ ((push ▷ Δ[1]).app _ w)).obj 0
  rw [pushHomotopy, toNerve_vertex, pullHomotopy, toNerve_vertex]
  change pushVal _ (((pullback.fst q _).app _
      ((fst _ _ : fiber q (vtx 0) ⊗ Δ[1] ⟶ fiber q (vtx 0)).app _ w)).obj 0) =
    pullVal _ (((push ≫ pullback.fst q _).app _
      ((fst _ _ : fiber q (vtx 0) ⊗ Δ[1] ⟶ fiber q (vtx 0)).app _ w)).obj 0)
  rw [push, pullback.lift_fst]
  change pushVal (((snd _ _ : fiber q (vtx 0) ⊗ Δ[1] ⟶ Δ[1]).app _ w) 0) _ =
    pullVal (((snd _ _ : fiber q (vtx 0) ⊗ Δ[1] ⟶ Δ[1]).app _ w) 0) (pushMap _)
  revert hc
  generalize ((snd _ _ : fiber q (vtx 0) ⊗ Δ[1] ⟶ Δ[1]).app _ w) 0 = t
  cases ((pullback.fst q (const (X := Δ[0]) (vtx 0))).app _
      ((fst _ _ : fiber q (vtx 0) ⊗ Δ[1] ⟶ fiber q (vtx 0)).app _ w)).obj 0 with
  | src a =>
    intro _
    fin_cases t
    · exact (congrArg NatCollage.src (hlv_dbl a)).symm
    · rfl
  | tgt b => intro h; exact absurd h (by change (1 : Fin 2) ≠ 0; decide)

/-- The adjunction `f_! ⊣ f^*` between doubling and halving in the bicategory of
quasi-categories: the unit is the identity `𝟙 = f^* f_!`, the counit is the homotopy
`f_! f^* ⟶ 𝟙`, and the triangle identities hold since the 2-cells between maps into a fiber are
unique. -/
noncomputable def adj : Bicategory.Adjunction pushQ pullQ where
  unit := eqToHom pushQ_pullQ.symm
  counit := CatEnrichedOrdinary.Hom.mk (Truncated.HomotopyCategory.homMk counitEdge)
  left_triangle := twoCell_eq _ _
  right_triangle := twoCell_eq _ _

/-- The pullback-pushforward adjunction `f_! ⊣ f^*` of the fibration over `Δ[1]` of the Galois
connection doubling ⊣ halving on `ℕ`: `q : N(collage) ⟶ Δ[1]`, `f` the edge `0 ⟶ 1`, `f_!`
doubling, `f^*` halving, with the coCartesian and Cartesian transports of the collage.
Witness: uncited. -/
noncomputable def natFiberAdjunction : FiberAdjunction q edge01 where
  push := pushQ
  pull := pullQ
  pushHomotopy := pushHomotopy
  pushHomotopy_over := pushHomotopy_over
  pushHomotopy_zero := pushHomotopy_zero
  pushHomotopy_one := pushHomotopy_one
  pushHomotopy_cocartesian := pushHomotopy_cocartesian
  pullHomotopy := pullHomotopy
  pullHomotopy_over := pullHomotopy_over
  pullHomotopy_zero := pullHomotopy_zero
  pullHomotopy_one := pullHomotopy_one
  pullHomotopy_cartesian := pullHomotopy_cartesian
  adj := adj
  unit_transport := by
    obtain ⟨P, hP⟩ := exists_isHomotopyClass (𝟙 _) pushQ _ _ _
      (overEdgeLift_zero _ _ _ pushHomotopy_over _ pushHomotopy_zero)
      (overEdgeLift_one _ _ _ pushHomotopy_over _ pushHomotopy_one)
    obtain ⟨Q, hQ⟩ := exists_isHomotopyClass pullQ (𝟙 _) _ _ _
      (overEdgeLift_zero _ _ _ pullHomotopy_over _ pullHomotopy_zero)
      (overEdgeLift_one _ _ _ pullHomotopy_over _ pullHomotopy_one)
    refine ⟨P, Q, hP, hQ, hP.eq ?_⟩
    have hu : (adj.unit).base = eqToHom (congrArg CatEnrichedOrdinary.homEquiv pushQ_pullQ.symm) :=
      base_eqToHom pushQ_pullQ.symm
    rw [hu, overEdgeLift_whisker _ _ push _ pullHomotopy_over _ pushHomotopy_over
      pushHomotopy_eq_whisker]
    erw [eqToHom_map]
    exact (hQ.hoPre _).eqToHom_comp _

/-- The coCartesian transport of the witness has a class from the inclusion of `C_0` to `f_!`
followed by the inclusion of `C_1`, as a morphism of the homotopy category of `C^{C_0}`. -/
theorem isHomotopyClass_pushHomotopy :
    ∃ P : (hoPost (fiber q (vtx 0)) (pullback.fst q (const (vtx 0)))).obj
        (CatEnrichedOrdinary.homEquiv (𝟙 (fiberQCat q (vtx 0)))) ⟶
      (hoPost (fiber q (vtx 0)) (pullback.fst q (const (vtx 1)))).obj
        (CatEnrichedOrdinary.homEquiv pushQ), IsHomotopyClass pushHomotopy P :=
  exists_isHomotopyClass _ _ _ _ _ pushHomotopy_zero pushHomotopy_one

/-- The vertex `src a` of the fiber over `0`. -/
noncomputable def srcVertex (a : ℕ) : (fiber q (vtx 0)) _⦋0⦌ :=
  yonedaEquiv (pullback.lift (yonedaEquiv.symm (ComposableArrows.mk₀ (NatCollage.src a)))
    (𝟙 Δ[0]) (nerveMapToSimplex_ext fun _ => SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl))

/-- The constant homotopy at the inclusion of `C_0` has no class from the inclusion to `f_!`
followed by the inclusion of `C_1`: its end is the inclusion, and `f_!` moves every vertex to the
fiber over `1`. -/
theorem not_isHomotopyClass_const :
    ¬ ∃ P : (hoPost (fiber q (vtx 0)) (pullback.fst q (const (vtx 0)))).obj
        (CatEnrichedOrdinary.homEquiv (𝟙 (fiberQCat q (vtx 0)))) ⟶
      (hoPost (fiber q (vtx 0)) (pullback.fst q (const (vtx 1)))).obj
        (CatEnrichedOrdinary.homEquiv pushQ),
      IsHomotopyClass (fst _ _ ≫ pullback.fst q (const (vtx 0))) P := by
  rintro ⟨P, e, he, -⟩
  obtain ⟨P', e', he', -⟩ := exists_isHomotopyClass (𝟙 (fiberQCat q (vtx 0)))
    (𝟙 (fiberQCat q (vtx 0))) (pullback.fst q (const (vtx 0))) (pullback.fst q (const (vtx 0)))
    (fst _ _ ≫ pullback.fst q (const (vtx 0))) (by rw [lift_fst_assoc, Category.id_comp]; rfl)
    (by rw [lift_fst_assoc, Category.id_comp]; rfl)
  have h := e.tgt_eq.symm.trans ((congrArg _ (he.trans he'.symm)).trans e'.tgt_eq)
  have h2 := congrArg (fun v => MonoidalClosed.uncurry (SSet.yonedaEquiv.symm v)) h
  change MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (MonoidalClosed.curry
      (fst _ Δ[0] ≫ push ≫ pullback.fst q (const (vtx 1)))))) =
    MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (MonoidalClosed.curry
      (fst _ Δ[0] ≫ 𝟙 _ ≫ pullback.fst q (const (vtx 0)))))) at h2
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_curry] at h2
  have h3 := congrArg (fun φ => (side ((φ.app _ ((srcVertex 0, SSet.stdSimplex.obj₀Equiv.symm 0) :
    (fiber q (vtx 0) ⊗ Δ[0] : SSet.{0}) _⦋0⦌)).obj 0)).down) h2
  change (side (((pullback.fst q (const (vtx 1))).app _ (push.app _ (srcVertex 0))).obj 0)).down =
    (side (((pullback.fst q (const (vtx 0))).app _ (srcVertex 0)).obj 0)).down at h3
  rw [side_fiber_vertex, side_fiber_vertex] at h3
  exact absurd h3 (by decide)

/-- The point of a vertex of the fiber over `0` after `f_!`. -/
theorem pt_push (c : (fiber q (vtx 0)) _⦋0⦌) :
    (fstS (push.app _ c)).obj 0 = pushMap ((fstS c).obj 0) := by
  have h : push ≫ pullback.fst _ _ = pullback.fst _ _ ≫ nerveMap monotone_pushMap.functor :=
    pullback.lift_fst _ _ _
  exact congrArg (fun φ => ((φ.app _ c : ComposableArrows _ 0).obj 0)) h

/-- The point of a vertex of the fiber over `1` after `f^*`. -/
theorem pt_pull (d : (fiber q (vtx 1)) _⦋0⦌) :
    (fstS (pull.app _ d)).obj 0 = pullMap ((fstS d).obj 0) := by
  have h : pull ≫ pullback.fst _ _ = pullback.fst _ _ ≫ nerveMap monotone_pullMap.functor :=
    pullback.lift_fst _ _ _
  exact congrArg (fun φ => ((φ.app _ d : ComposableArrows _ 0).obj 0)) h

/-- The adjunction `f_! ⊣ f^*` of the witness on the points of the collage: for vertices `c` of
the fiber `C_0` and `d` of `C_1`, the point of `f_! c` lies below that of `d` in the collage iff
the point of `c` lies below that of `f^* d`; here `2 a ≤ b ↔ a ≤ b / 2`. The statement about
edges of the fibers is `natFiberAdjunction_first_edge`. -/
theorem natFiberAdjunction_first (c : (fiber q (vtx 0)) _⦋0⦌) (d : (fiber q (vtx 1)) _⦋0⦌) :
    (fstS (natFiberAdjunction.push.hom.app _ c)).obj 0 ≤ (fstS d).obj 0 ↔
      (fstS c).obj 0 ≤ (fstS (natFiberAdjunction.pull.hom.app _ d)).obj 0 := by
  change (fstS (push.app _ c)).obj 0 ≤ _ ↔ _ ≤ (fstS (pull.app _ d)).obj 0
  rw [pt_push, pt_pull]
  have hc := side_fiber_vertex 0 c
  have hd := side_fiber_vertex 1 d
  revert hc hd
  cases (fstS c).obj 0 with
  | tgt b => intro hc; exact absurd hc (by change (1 : Fin 2) ≠ 0; decide)
  | src a =>
    cases (fstS d).obj 0 with
    | src a' => intro _ hd; exact absurd hd (by change (0 : Fin 2) ≠ 1; decide)
    | tgt b => intro _ _; exact gc_dbl_hlv a b

/-- The collage fibration of doubling ⊣ halving has a pushforward–pullback adjunction along
`0 ⟶ 1`, whose Cartesian edge into the vertex `1` of the fiber over `1` is not coCartesian. -/
theorem nonempty_natFiberAdjunction : Nonempty (FiberAdjunction q edge01) :=
  ⟨natFiberAdjunction⟩

/-- Separation: the composite `f_! f^*` of the witness is not the identity of the fiber `C_1`
(it sends the vertex `tgt 1` to `tgt 0`). -/
theorem natFiberAdjunction_sep_counit :
    natFiberAdjunction.pull ≫ natFiberAdjunction.push ≠ 𝟙 _ :=
  fun h => pull_push_ne (congrArg (fun φ => φ.hom) h)

/-- The composite `f^* f_!` of the witness is the identity of the fiber `C_0`: halving after
doubling is the identity. -/
theorem natFiberAdjunction_unit_eq :
    natFiberAdjunction.push ≫ natFiberAdjunction.pull = 𝟙 _ :=
  pushQ_pullQ

/-- Separation: `f^*` identifies the distinct objects `0` and `1` of `C_1`. -/
theorem natFiberAdjunction_sep_pull :
    natFiberAdjunction.pull.hom.app _ (tgtVertex 0) =
        natFiberAdjunction.pull.hom.app _ (tgtVertex 1) ∧ tgtVertex 0 ≠ tgtVertex 1 := by
  refine ⟨fiber_ext' fun j => ?_, fun h => ?_⟩
  · fin_cases j
    erw [vertex_zero, vertex_zero]
    change (fstS (pull.app _ _)).obj 0 = (fstS (pull.app _ _)).obj 0
    rw [pt_pull, pt_pull]
    erw [fst_tgtVertex, fst_tgtVertex]
    rfl
  · have := congrArg (fun v => (fstS v).obj 0) h
    erw [fst_tgtVertex, fst_tgtVertex] at this
    exact absurd (NatCollage.tgt.inj this) (by decide)

/-- The `1`-st face of an edge is its vertex `0`. -/
theorem δ_one_eq_vertex (K : SSet.{0}) (y : K _⦋1⦌) : K.δ 1 y = vertex K y 0 := by
  have : SimplexCategory.δ (1 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by fin_cases i; rfl))
  simp only [SimplicialObject.δ, vertex, this]

/-- The `0`-th face of an edge is its vertex `1`. -/
theorem δ_zero_eq_vertex (K : SSet.{0}) (y : K _⦋1⦌) : K.δ 0 y = vertex K y 1 := by
  have : SimplexCategory.δ (0 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by fin_cases i; rfl))
  simp only [SimplicialObject.δ, vertex, this]

/-- In a fiber of the collage fibration there is an edge `x ⟶ y` iff the point of `x` lies
below the point of `y` in the collage. -/
theorem nonempty_edge_fiber_iff {k : Fin 2} (x y : (fiber q (vtx k)) _⦋0⦌) :
    Nonempty (Edge x y) ↔ (fstS x).obj 0 ≤ (fstS y).obj 0 := by
  constructor
  · rintro ⟨e⟩
    have h := nerve_vertex_le (pullback.fst q (const (X := Δ[0]) (vtx k))) e.edge
    rw [e.src_eq, e.tgt_eq] at h
    exact h
  · intro h
    have hm : Monotone ![(fstS x).obj 0, (fstS y).obj 0] := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact le_rfl
      · exact h
      · exact absurd hij (by decide)
      · exact le_rfl
    have hk : ∀ j, (side (![(fstS x).obj 0, (fstS y).obj 0] j)).down = k := by
      intro j
      fin_cases j
      · exact side_fiber_vertex k x
      · exact side_fiber_vertex k y
    refine ⟨Edge.mk (mkSimplex k _ hm hk) ?_ ?_⟩
    · refine fiber_ext' fun j => ?_
      fin_cases j
      erw [vertex_zero, vertex_zero, δ_one_eq_vertex, fstS_vertex, fstS_mkSimplex]
      rfl
    · refine fiber_ext' fun j => ?_
      fin_cases j
      erw [vertex_zero, vertex_zero, δ_zero_eq_vertex, fstS_vertex, fstS_mkSimplex]
      rfl

/-- The first theorem on `FiberAdjunction` at the witness (Hopkins–Lurie, Notation 4.1.1: the
functors `f_!` and `f^*` are adjoint), on edges of the fibers: for vertices `c` of `C_0` and `d`
of `C_1` there is an edge `f_! c ⟶ d` in `C_1` iff there is an edge `c ⟶ f^* d` in `C_0`. -/
theorem natFiberAdjunction_first_edge (c : (fiber q (vtx 0)) _⦋0⦌)
    (d : (fiber q (vtx 1)) _⦋0⦌) :
    Nonempty (Edge (natFiberAdjunction.push.hom.app _ c) d) ↔
      Nonempty (Edge c (natFiberAdjunction.pull.hom.app _ d)) := by
  rw [nonempty_edge_fiber_iff, nonempty_edge_fiber_iff]
  exact natFiberAdjunction_first c d

/-- The coCartesian transport of the witness, lifted to `C ×_X Δ¹` over the edge `0 ⟶ 1`, has a
class from the inclusion of `C_0` over `0` to `f_!` followed by the inclusion of `C_1` over `1`. -/
theorem isHomotopyClass_overEdgeLift_push :
    ∃ P : (hoPost (fiber q (vtx 0)) (overEdgeSrc q edge01)).obj
        (CatEnrichedOrdinary.homEquiv (𝟙 (fiberQCat q (vtx 0)))) ⟶
      (hoPost (fiber q (vtx 0)) (overEdgeTgt q edge01)).obj
        (CatEnrichedOrdinary.homEquiv pushQ),
      IsHomotopyClass (overEdgeLift q edge01 pushHomotopy pushHomotopy_over) P :=
  exists_isHomotopyClass _ _ _ _ _
    (overEdgeLift_zero _ _ _ pushHomotopy_over _ pushHomotopy_zero)
    (overEdgeLift_one _ _ _ pushHomotopy_over _ pushHomotopy_one)

/-- The lifted coCartesian transport of the witness is `f_!` whiskered with the lifted Cartesian
transport: the class of the first is the image under precomposition with `f_!` of the class of
the second (halving after doubling is the identity). -/
theorem isHomotopyClass_hoPre_pullLift :
    ∃ Q : (hoPost (fiber q (vtx 1)) (overEdgeSrc q edge01)).obj
        (CatEnrichedOrdinary.homEquiv pullQ) ⟶
      (hoPost (fiber q (vtx 1)) (overEdgeTgt q edge01)).obj
        (CatEnrichedOrdinary.homEquiv (𝟙 (fiberQCat q (vtx 1)))),
      IsHomotopyClass (overEdgeLift q edge01 pullHomotopy pullHomotopy_over) Q ∧
      IsHomotopyClass (overEdgeLift q edge01 pushHomotopy pushHomotopy_over)
        ((hoPre push (overEdge q edge01)).map Q) := by
  obtain ⟨Q, hQ⟩ := exists_isHomotopyClass pullQ (𝟙 _) _ _ _
    (overEdgeLift_zero _ _ _ pullHomotopy_over _ pullHomotopy_zero)
    (overEdgeLift_one _ _ _ pullHomotopy_over _ pullHomotopy_one)
  refine ⟨Q, hQ, ?_⟩
  rw [overEdgeLift_whisker _ _ push _ pullHomotopy_over _ pushHomotopy_over
    pushHomotopy_eq_whisker]
  exact hQ.hoPre _

/-- The inclusions into `C ×_X Δ¹` keep the base coordinate: the inclusion of `C_0` over `0`
differs from `f_!` followed by the inclusion of `C_1` over `1`, though both are maps from `C_0`
that the transport joins. -/
theorem overEdgeSrc_ne_push_comp_overEdgeTgt :
    overEdgeSrc q edge01 ≠ push ≫ overEdgeTgt q edge01 := by
  intro h
  have h2 := congrArg (· ≫ pullback.snd q (SSet.yonedaEquiv.symm edge01.edge)) h
  rw [overEdgeSrc, pullback.lift_snd, Category.assoc, overEdgeTgt, pullback.lift_snd,
    comp_const] at h2
  have h3 := congrArg (fun φ => φ.app _ (srcVertex 0)) h2
  change (SSet.stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{0}) _⦋0⦌) =
    SSet.stdSimplex.obj₀Equiv.symm 1 at h3
  exact absurd (SSet.stdSimplex.obj₀Equiv.symm.injective h3) (by decide)

/-- The unit of the witness runs from the identity of `C_0` to doubling followed by halving, which
is the identity; halving followed by doubling is not (it sends `1` to `0`). -/
theorem natFiberAdjunction_unit_orientation :
    ∃ η : 𝟙 (fiberQCat q (vtx 0)) ⟶ natFiberAdjunction.push ≫ natFiberAdjunction.pull,
      η = natFiberAdjunction.adj.unit ∧
        natFiberAdjunction.push ≫ natFiberAdjunction.pull = 𝟙 _ :=
  ⟨_, rfl, pushQ_pullQ⟩

end NatModel

end AmbidexterityBeckChevalleyModels

namespace SSet

open ExactFunctorSanity

variable {X : SSet.{u}}

/-- Exponentials out of the initial simplicial set are terminal. -/
noncomputable def AmbiBCSanity.isTerminalIhomInitial (Y : SSet.{u}) :
    IsTerminal ((ihom (⊥_ SSet.{u})).obj Y) :=
  IsTerminal.ofIso isTerminalTensorUnit (powZero (C := SSet.{u}) (B := Y) initialIsInitial).symm

/-- Terminal vertices are invariant under isomorphism. -/
theorem AmbiBCSanity.isHomTerminal_of_iso {P Q : SSet.{u}} (e : P ≅ Q) {v : P _⦋0⦌}
    (h : IsHomTerminal P v) : IsHomTerminal Q (e.hom.app _ v) := by
  intro w
  obtain ⟨w, rfl⟩ : ∃ w', e.hom.app _ w' = w :=
    ⟨e.inv.app _ w, by simp only [Iso.inv_hom_id_app_apply]⟩
  exact trivialFibrations_toUnit_of_iso (asIso (homSpaceMap e.hom w v)) (h w)

/-- Over a diagram indexed by the initial simplicial set, the apex map of the cone space
is an isomorphism. -/
theorem AmbiBCSanity.isIso_coneSpace_snd_initial (p : ⊥_ SSet.{u} ⟶ X) :
    IsIso (pullback.snd _ _ : coneSpace p ⟶ X) := by
  have : IsIso (lift ((ihom (⊥_ SSet.{u})).map (X.evVertex 0))
      ((ihom (⊥_ SSet.{u})).map (X.evVertex 1))) :=
    isIso_of_isTerminal (AmbiBCSanity.isTerminalIhomInitial _)
      (isTerminalTensor (AmbiBCSanity.isTerminalIhomInitial _)
        (AmbiBCSanity.isTerminalIhomInitial _)) _
  infer_instance

open AmbiBCSanity

/-- A degenerate edge need not be coCartesian over a map that is no inner fibration. Let `τ` be a
2-simplex of `X` that is not constant, though its left horn `Λ[2, 0]` is constant at `x`. Then the
degenerate edge of `Δ⁰` is not coCartesian over `const x : Δ⁰ ⟶ X`: the constant horn over `τ` would
lift to `Δ⁰`, so `τ` would be `const x`. The plane has such a singular 2-simplex, which is not
written out here.
Catalogue: qt-def-cocartesian-morphism. -/
theorem not_isCocartesianEdge_const (x : X _⦋0⦌) (τ : Δ[2] ⟶ X) (h : Λ[2, 0].ι ≫ τ = const x)
    (hτ : τ ≠ const x) (e : (Δ[0] : SSet.{u}) _⦋1⦌) :
    ¬ IsCocartesianEdge (const x : Δ[0] ⟶ X) e := by
  intro hc
  have : Subsingleton ((Δ[0] : SSet.{u}) _⦋1⦌) := SSet.stdSimplex.objEquiv.subsingleton
  have sq : CommSq (SSet.stdSimplex.isTerminalObj₀.from _) Λ[2, 0].ι (const x) τ :=
    ⟨by rw [comp_const, h]⟩
  obtain ⟨⟨l, -, hl⟩⟩ := hc 0 _ τ (Subsingleton.elim _ _) sq
  exact hτ (by rw [← hl, comp_const])

/-- Limit cones over the empty diagram (Example 6.2.8): a cone over `p : ⊥_ SSet ⟶ X` is a limit
cone exactly when its apex is a terminal vertex of `X`, since the apex map of the cone space is
an isomorphism onto `X`.
Catalogue: ht-def-limit. -/
theorem isLimitCone_initial_iff (p : ⊥_ SSet.{u} ⟶ X) (c : (coneSpace p) _⦋0⦌) :
    IsLimitCone c ↔ IsHomTerminal X ((pullback.snd _ _ : coneSpace p ⟶ X).app _ c) := by
  have := isIso_coneSpace_snd_initial p
  refine ⟨fun h => isHomTerminal_of_iso (asIso (pullback.snd _ _)) h, fun h => ?_⟩
  have h' := isHomTerminal_of_iso (asIso (pullback.snd _ _ : coneSpace p ⟶ X)).symm h
  change IsHomTerminal _ ((asIso (pullback.snd _ _ : coneSpace p ⟶ X)).inv.app _
    ((asIso (pullback.snd _ _ : coneSpace p ⟶ X)).hom.app _ c)) at h'
  rwa [Iso.hom_inv_id_app_apply] at h'

end SSet

namespace SSet

/-- Terminal vertices of the nerve of a preorder: the vertex `a` is terminal exactly when every
element of `P` lies below `a`, because `Map(b, a)` is a point when `b ≤ a` and is empty
otherwise. -/
theorem isHomTerminal_nerve_iff {P : Type u} [Preorder P] (a : P) :
    IsHomTerminal (nerve P) (nerveEquiv.symm a) ↔ ∀ b : P, b ≤ a := by
  constructor
  · intro h b
    exact (trivialFibrations_toUnit_homSpace_nerve_iff b a).1 (h _)
  · intro h w
    obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective w
    exact (trivialFibrations_toUnit_homSpace_nerve_iff b a).2 (h b)

/-- The nerve of a preorder is a quasi-category, so the examples below are terminal objects of
∞-categories in the sense of the source. -/
theorem quasicategory_nerve_preorder (P : Type u) [Preorder P] : (nerve P).Quasicategory :=
  inferInstance

/-- The greatest element of a preorder is a terminal vertex of its nerve. -/
theorem isHomTerminal_nerve_top (P : Type u) [Preorder P] [OrderTop P] :
    IsHomTerminal (nerve P) (nerveEquiv.symm ⊤) :=
  (isHomTerminal_nerve_iff ⊤).2 fun _ => le_top

/-- The example: in the nerve of `0 < 1`, which is `Δ¹`, the vertex `1` is terminal. -/
theorem isHomTerminal_nerve_fin_two_one : IsHomTerminal (nerve (Fin 2)) (nerveEquiv.symm 1) :=
  (isHomTerminal_nerve_iff 1).2 fun b => Fin.le_last b

/-- The near miss: in the nerve of `0 < 1` the vertex `0` is not terminal, since `Map(1, 0)` is
empty. -/
theorem not_isHomTerminal_nerve_fin_two_zero :
    ¬ IsHomTerminal (nerve (Fin 2)) (nerveEquiv.symm 0) := fun h =>
  absurd ((isHomTerminal_nerve_iff 0).1 h 1) (by decide)

/-- The nerve of `0 < 1` has two distinct vertices, and exactly one of them, `1`, is terminal. -/
theorem isHomTerminal_nerve_fin_two_iff :
    (nerveEquiv.symm 0 : (nerve (Fin 2)) _⦋0⦌) ≠ nerveEquiv.symm 1 ∧
      ∀ v : (nerve (Fin 2)) _⦋0⦌, IsHomTerminal (nerve (Fin 2)) v ↔ v = nerveEquiv.symm 1 := by
  refine ⟨fun h => absurd (nerveEquiv.symm.injective h) (by decide), fun v => ?_⟩
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective v
  rw [isHomTerminal_nerve_iff]
  constructor
  · intro h
    exact congrArg nerveEquiv.symm (le_antisymm (Fin.le_last a) (h 1))
  · intro h b
    have ha : a = 1 := nerveEquiv.symm.injective h
    rw [ha]
    exact Fin.le_last b

/-- A vertex with edges in and out: in the nerve of `0 < 1 < 2` the vertex `2` is terminal,
while `1`, which receives an edge from `0` and sends one to `2`, is not. -/
theorem isHomTerminal_nerve_fin_three :
    IsHomTerminal (nerve (Fin 3)) (nerveEquiv.symm 2) ∧
      ¬ IsHomTerminal (nerve (Fin 3)) (nerveEquiv.symm 1) :=
  ⟨(isHomTerminal_nerve_iff 2).2 fun b => Fin.le_last b,
    fun h => absurd ((isHomTerminal_nerve_iff 1).1 h 2) (by decide)⟩

/-- A quasi-category without a terminal object: no vertex of the nerve of `ℕ` is terminal. -/
theorem not_isHomTerminal_nerve_nat (n : ℕ) : ¬ IsHomTerminal (nerve ℕ) (nerveEquiv.symm n) :=
  fun h => absurd ((isHomTerminal_nerve_iff n).1 h (n + 1)) (Nat.not_succ_le_self n)

/-- Terminal is not initial: in the nerve of `0 < 1` the vertex `0` is initial and not terminal,
and the vertex `1` is terminal and not initial. -/
theorem isHomInitial_nerve_fin_two_zero_and_not_isHomTerminal :
    (IsHomInitial (nerve (Fin 2)) (nerveEquiv.symm 0) ∧
        ¬ IsHomTerminal (nerve (Fin 2)) (nerveEquiv.symm 0)) ∧
      IsHomTerminal (nerve (Fin 2)) (nerveEquiv.symm 1) ∧
        ¬ IsHomInitial (nerve (Fin 2)) (nerveEquiv.symm 1) := by
  refine ⟨⟨fun w => ?_, not_isHomTerminal_nerve_fin_two_zero⟩,
    isHomTerminal_nerve_fin_two_one, fun h => ?_⟩
  · obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective w
    exact (trivialFibrations_toUnit_homSpace_nerve_iff 0 b).2 (Fin.zero_le b)
  · exact absurd ((trivialFibrations_toUnit_homSpace_nerve_iff (1 : Fin 2) 0).1 (h _))
      (by decide)

/-- Weak contractibility in its combinatorial form: a vertex `v` is terminal exactly when, for
every vertex `w`, every sphere `∂Δ[n] ⟶ Map(w, v)` extends over the simplex `Δ[n]`. For `n = 0`
this says that `Map(w, v)` has a vertex, for `n = 1` that any two of its vertices are joined by
an edge. -/
theorem isHomTerminal_iff_forall_boundary {Q : SSet.{u}} (v : Q _⦋0⦌) :
    IsHomTerminal Q v ↔ ∀ (w : Q _⦋0⦌) (n : ℕ) (s : (∂Δ[n] : SSet.{u}) ⟶ homSpace Q w v),
      ∃ d : Δ[n] ⟶ homSpace Q w v, ∂Δ[n].ι ≫ d = s :=
  forall_congr' fun _ => trivialFibrations_toUnit_iff_boundary _

/-- Every mapping space into a terminal vertex is a Kan complex, so that filling all its spheres
makes it weakly contractible. -/
theorem IsHomTerminal.kanComplex_homSpace {Q : SSet.{u}} {v : Q _⦋0⦌} (h : IsHomTerminal Q v)
    (w : Q _⦋0⦌) : KanComplex (homSpace Q w v) :=
  kanComplex_of_trivialFibrations_toUnit (h w)

/-- Every vertex has an edge to a terminal vertex. -/
theorem IsHomTerminal.nonempty_edge {Q : SSet.{u}} {v : Q _⦋0⦌} (h : IsHomTerminal Q v)
    (w : Q _⦋0⦌) : Nonempty (Edge w v) := by
  obtain ⟨x⟩ := nonempty_hom_of_trivialFibrations_toUnit (h w)
  exact nonempty_edge_of_homSpace Q w v x

/-- Two terminal vertices are joined by edges in both directions. -/
theorem IsHomTerminal.nonempty_edge_and_nonempty_edge {Q : SSet.{u}} {v v' : Q _⦋0⦌}
    (h : IsHomTerminal Q v) (h' : IsHomTerminal Q v') :
    Nonempty (Edge v v') ∧ Nonempty (Edge v' v) :=
  ⟨h'.nonempty_edge v, h.nonempty_edge v'⟩

/-! ### Cones in nerves -/

/-- The legs of a cone run from the apex to the diagram: their ends at `0` form the constant
diagram at the apex and their ends at `1` the diagram itself. -/
theorem coneLegs_ends {K X : SSet.{u}} {p : K ⟶ X} (c : (coneSpace p) _⦋0⦌) :
    ((ihom K).map (X.evVertex 0)).app _ (coneLegs c) =
        (curry (snd K X ≫ X.toEHomStdSimplexZero)).app _ (coneApex c) ∧
      ((ihom K).map (X.evVertex 1)).app _ (coneLegs c) =
        diagramVertex (p ≫ X.toEHomStdSimplexZero) := by
  have h := congrArg (fun φ => φ.app (Opposite.op ⦋0⦌) c)
    (pullback.condition (f := lift ((ihom K).map (X.evVertex 0)) ((ihom K).map (X.evVertex 1)))
      (g := lift (curry (snd K X ≫ X.toEHomStdSimplexZero))
        (const (diagramVertex (p ≫ X.toEHomStdSimplexZero)))))
  refine ⟨congrArg Prod.fst h, (congrArg Prod.snd h).trans ?_⟩
  show (const (diagramVertex (p ≫ X.toEHomStdSimplexZero)) :
    X ⟶ (ihom K).obj (sHom Δ[0] X)).app (Opposite.op ⦋0⦌)
      ((pullback.snd _ _ : coneSpace p ⟶ X).app (Opposite.op ⦋0⦌) c) = _
  exact SSet.const_app_vertex (diagramVertex (p ≫ X.toEHomStdSimplexZero)) _

/-- In the nerve of a category, the legs of the cone of a pullback cone are its functor
`Fin 2 × WalkingCospan ⥤ C`, the legs of the cone together with the cospan. -/
theorem coneLegs_pullbackCone {C : Type u} [SmallCategory C] {x y'' y : C} {f : x ⟶ y}
    {g : y'' ⟶ y} (s : PullbackCone f g) :
    coneLegs (NerveFiberLegs.coneVertex s) = NerveFiberLegs.coneLegsVertex s :=
  NerveFiberLegs.coneLegs_coneVertex s

/-- In the nerve of a category, the square of a pullback cone along an arm of the cospan has as
one triangle the leg followed by the arm, and as the other the degenerate edge at the apex
followed by the composite. -/
theorem coneSquare_pullbackCone {C : Type u} [SmallCategory C] {x y'' y : C} {f : x ⟶ y}
    {g : y'' ⟶ y} (s : PullbackCone f g) (hs : IsLimit s) :
    ∃ c : (coneSpace (hornCospan.{u} (NervePushout.edgeOf f) (NervePushout.edgeOf g))) _⦋0⦌,
      (nerve C).δ 2 (squareTriangle (coneSquare c horn₂₂.ι₀₂) 0) = ComposableArrows.mk₁ s.fst ∧
      (nerve C).δ 2 (squareTriangle (coneSquare c horn₂₂.ι₁₂) 0) = ComposableArrows.mk₁ s.snd ∧
      (nerve C).δ 0 (squareTriangle (coneSquare c horn₂₂.ι₀₂) 0) = ComposableArrows.mk₁ f ∧
      IsLimitCone c := by
  obtain ⟨c, h₂, -, h₁, -, hc⟩ := NerveFiberLegs.isPullbackSquare_nerve s hs
  refine ⟨c, ?_, ?_, ?_, hc⟩
  · rw [h₂]; exact (NerveFiberLegs.pbτ₂ s).d₂
  · rw [h₁]; exact (NerveFiberLegs.pbτ₁ s).d₂
  · rw [h₂]; exact (NerveFiberLegs.pbτ₂ s).d₀

/-- The square of a cone along an edge `e` of the diagram has both its vertices at `0` in the
cone direction at the apex and the two at `1` at the diagram's values at the ends of `e`. -/
theorem coneSquare_vertices {K X : SSet.{u}} {p : K ⟶ X} (c : (coneSpace p) _⦋0⦌)
    (e : Δ[1] ⟶ K) (b : (Δ[1] : SSet.{u}) _⦋0⦌) :
    (coneSquare c e).app _ (SSet.stdSimplex.obj₀Equiv.symm 0, b) = coneApex c ∧
      (coneSquare c e).app _ (SSet.stdSimplex.obj₀Equiv.symm 1, b) = p.app _ (e.app _ b) :=
  ⟨(ChaoticNerve.coneSquare_app c e _ b).trans (ChaoticNerve.coneLegs_zero c _),
    (ChaoticNerve.coneSquare_app c e _ b).trans (ChaoticNerve.coneLegs_one c _)⟩

/-- In the nerve of a category, pullback squares are the pullback squares of the category. -/
theorem isPullbackSquare_nerve_iff_isPullback {C : Type u} [SmallCategory C] {p x y'' y : C}
    {f : x ⟶ y} {g : y'' ⟶ y} (a : p ⟶ x) (b : p ⟶ y'') (w : a ≫ f = b ≫ g) :
    IsPullbackSquare (NerveFiberLegs.pbτ₁ (PullbackCone.mk a b w))
        (NerveFiberLegs.pbτ₂ (PullbackCone.mk a b w)) ↔ IsPullback a b f g :=
  NerveFiberLegs.isPullbackSquare_nerve_iff a b w

/-- In a nerve, the transpose of a pullback square is a pullback square. -/
theorem isPullbackSquare_nerve_flip {C : Type u} [SmallCategory C] {p x y'' y : C} {f : x ⟶ y}
    {g : y'' ⟶ y} {a : p ⟶ x} {b : p ⟶ y''} (w : a ≫ f = b ≫ g)
    (h : IsPullbackSquare (NerveFiberLegs.pbτ₁ (PullbackCone.mk a b w))
      (NerveFiberLegs.pbτ₂ (PullbackCone.mk a b w))) :
    IsPullbackSquare (NerveFiberLegs.pbτ₁ (PullbackCone.mk b a w.symm))
      (NerveFiberLegs.pbτ₂ (PullbackCone.mk b a w.symm)) :=
  (isPullbackSquare_nerve_iff_isPullback b a w.symm).2
    ((isPullbackSquare_nerve_iff_isPullback a b w).1 h).flip

/-- In a nerve, if the right square is a pullback square, then the left square is one exactly
when the outer rectangle is. -/
theorem isPullbackSquare_nerve_paste_iff {C : Type u} [SmallCategory C] {p x₁ x y₁ y₂ y : C}
    {h₁₁ : p ⟶ x₁} {h₁₂ : x₁ ⟶ x} {v₁₁ : p ⟶ y₁} {v₁₂ : x₁ ⟶ y₂} {f : x ⟶ y} {h₂₁ : y₁ ⟶ y₂}
    {h₂₂ : y₂ ⟶ y} (w₁ : h₁₁ ≫ v₁₂ = v₁₁ ≫ h₂₁) (w₂ : h₁₂ ≫ f = v₁₂ ≫ h₂₂)
    (w : (h₁₁ ≫ h₁₂) ≫ f = v₁₁ ≫ h₂₁ ≫ h₂₂)
    (h : IsPullbackSquare (NerveFiberLegs.pbτ₁ (PullbackCone.mk h₁₂ v₁₂ w₂))
      (NerveFiberLegs.pbτ₂ (PullbackCone.mk h₁₂ v₁₂ w₂))) :
    IsPullbackSquare (NerveFiberLegs.pbτ₁ (PullbackCone.mk (h₁₁ ≫ h₁₂) v₁₁ w))
        (NerveFiberLegs.pbτ₂ (PullbackCone.mk (h₁₁ ≫ h₁₂) v₁₁ w)) ↔
      IsPullbackSquare (NerveFiberLegs.pbτ₁ (PullbackCone.mk h₁₁ v₁₁ w₁))
        (NerveFiberLegs.pbτ₂ (PullbackCone.mk h₁₁ v₁₁ w₁)) := by
  rw [isPullbackSquare_nerve_iff_isPullback, isPullbackSquare_nerve_iff_isPullback]
  exact IsPullback.paste_horiz_iff ((isPullbackSquare_nerve_iff_isPullback h₁₂ v₁₂ w₂).1 h) w₁

/-- The subsets of a two-point set: the square of `∅ ⊆ {0}, {1} ⊆ {0, 1}` is a pullback square
of the nerve, and the square `∅ ⊆ {0}, {0} ⊆ {0, 1}` is not. -/
theorem isPullbackSquare_nerve_subsets :
    (∀ (a : (∅ : Finset (Fin 2)) ⟶ {0}) (b : (∅ : Finset (Fin 2)) ⟶ {1})
        (f : ({0} : Finset (Fin 2)) ⟶ {0, 1}) (g : ({1} : Finset (Fin 2)) ⟶ {0, 1}),
      IsPullbackSquare (NerveFiberLegs.pbτ₁ (PullbackCone.mk a b (Subsingleton.elim (a ≫ f) _)))
        (NerveFiberLegs.pbτ₂ (PullbackCone.mk a b (Subsingleton.elim (a ≫ f) (b ≫ g))))) ∧
    ∀ (a : (∅ : Finset (Fin 2)) ⟶ {0}) (f : ({0} : Finset (Fin 2)) ⟶ {0, 1}),
      ¬ IsPullbackSquare (NerveFiberLegs.pbτ₁ (PullbackCone.mk (f := f) (g := f) a a rfl))
        (NerveFiberLegs.pbτ₂ (PullbackCone.mk (f := f) (g := f) a a rfl)) := by
  refine ⟨fun a b f g => ?_, fun a f h => ?_⟩
  · rw [isPullbackSquare_nerve_iff_isPullback]
    refine ⟨⟨Subsingleton.elim _ _⟩, ⟨PullbackCone.isLimitAux' _ fun s => ⟨homOfLE ?_,
      Subsingleton.elim _ _, Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩⟩⟩
    intro i hi
    have h₀ := leOfHom s.fst hi
    have h₁ := leOfHom s.snd hi
    rw [Finset.mem_singleton] at h₀ h₁
    exact absurd (h₀.symm.trans h₁) (by decide)
  · have hp := (isPullbackSquare_nerve_iff_isPullback a a rfl).1 h
    exact absurd (leOfHom (hp.lift (𝟙 _) (𝟙 _) rfl)) (by decide)

/-- It matters how a square commutes: of the squares with the same four edges and the `2`-cells `a`
and `b` in their two triangles, in the nerve of a `(2,1)`-category, those with `a ≠ b` are pullback
squares and those with `a = b` are not. -/
theorem isPullbackSquare_loopSquare_iff (a b : Bool) :
    IsPullbackSquare (LoopSquare.tri 1 a) (LoopSquare.tri 0 b) ↔ a ≠ b :=
  LoopSquare.isPullbackSquare_iff a b

/-- Two triangles with a common diagonal do not decide which cone over the cospan is meant: there
are a square that is no pullback square and two limit cones with its triangles, the first of which
differs from it by a homotopy of the diagonal on the side of `f` alone, the second by one on the
side of `g` alone. -/
theorem exists_isLimitCone_of_not_isPullbackSquare :
    ∃ (X : SSet.{0}) (p x y'' y : X _⦋0⦌) (f'' : Edge p y'') (g : Edge y'' y) (g'' : Edge p x)
      (f : Edge x y) (h : Edge p y) (τ₁ : Edge.CompStruct f'' g h) (τ₂ : Edge.CompStruct g'' f h),
      ¬ IsPullbackSquare τ₁ τ₂ ∧
      (∃ c : (coneSpace (hornCospan f g)) _⦋0⦌, IsLimitCone c ∧
        squareTriangle (coneSquare c horn₂₂.ι₀₂) 0 = τ₂.simplex ∧
        squareTriangle (coneSquare c horn₂₂.ι₁₂) 0 = τ₁.simplex ∧
        squareTriangle (coneSquare c horn₂₂.ι₁₂) 1 = X.σ 0 h.edge) ∧
      ∃ c : (coneSpace (hornCospan f g)) _⦋0⦌, IsLimitCone c ∧
        squareTriangle (coneSquare c horn₂₂.ι₀₂) 0 = τ₂.simplex ∧
        squareTriangle (coneSquare c horn₂₂.ι₁₂) 0 = τ₁.simplex ∧
        squareTriangle (coneSquare c horn₂₂.ι₀₂) 1 = X.σ 0 h.edge := by
  refine ⟨LoopSquare.sset, _, _, _, _, _, _, _, _, _, LoopSquare.tri 1 false,
    LoopSquare.tri 0 false, fun h => (LoopSquare.isPullbackSquare_iff _ _).1 h rfl, ?_⟩
  erw [LoopSquare.hornCospan_eq]
  obtain ⟨c, hc⟩ := LoopSquare.exists_cone (fun _ => false) ![true, false]
  obtain ⟨d, hd⟩ := LoopSquare.exists_cone (fun _ => false) ![false, true]
  refine ⟨⟨c, LoopSquare.isLimitCone_of_tot c ?_, (hc 0).1, (hc 1).1, (hc 1).2.2 rfl⟩,
    d, LoopSquare.isLimitCone_of_tot d ?_, (hd 0).1, (hd 1).1, (hd 0).2.2 rfl⟩
  · rw [LoopSquare.tot_eq, (hc 0).1, (hc 0).2.1, (hc 1).1, (hc 1).2.1]
    rfl
  · rw [LoopSquare.tot_eq, (hd 0).1, (hd 0).2.1, (hd 1).1, (hd 1).2.1]
    rfl

end SSet

namespace SSet

universe v w

/-! ### Terminal objects: weak contractibility, ordinary categories, uniqueness -/

/-- The notion of the source given back: in a quasi-category a vertex is terminal exactly when
every mapping space into it is weakly contractible, since these mapping spaces are Kan
complexes. -/
theorem isHomTerminal_iff_forall_isWeakEquivalence {Q : SSet.{u}} [Quasicategory Q]
    (v : Q _⦋0⦌) :
    IsHomTerminal Q v ↔ ∀ w : Q _⦋0⦌, IsWeakEquivalence (toUnit (homSpace Q w v)) := by
  refine ⟨fun h w => isWeakEquivalence_of_trivialFibrations (h w), fun h w => ?_⟩
  have := kanComplex_homSpace_of_quasicategory w v
  exact trivialFibrations_toUnit_of_isWeakEquivalence (h w)

/-- In the nerve of any category the vertex of `x` is terminal exactly when `x` is a terminal
object, one with exactly one morphism from every object. -/
theorem isHomTerminal_nerve_iff_nonempty_isTerminal {D : Type u} [Category.{w} D] (x : D) :
    IsHomTerminal (nerve D) (nerveEquiv.symm x) ↔ Nonempty (IsTerminal x) := by
  constructor
  · intro h
    have hu : ∀ y : D, Nonempty (Unique (y ⟶ x)) := fun y =>
      (trivialFibrations_toUnit_homSpace_nerve_iff_unique y x).1 (h (nerveEquiv.symm y))
    exact ⟨IsTerminal.ofUniqueHom (fun y => (hu y).some.default)
      (fun y f => (hu y).some.uniq f)⟩
  · rintro ⟨hx⟩ z
    obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective z
    exact (trivialFibrations_toUnit_homSpace_nerve_iff_unique y x).2
      ⟨⟨⟨hx.from y⟩, fun _ => hx.hom_ext _ _⟩⟩

/-- A category that is not a preorder: in the nerve of the category of types the type with one
element is terminal and the type with two elements is not, though every nonempty mapping space
into it has a vertex. -/
theorem isHomTerminal_nerve_type :
    IsHomTerminal (nerve (Type u)) (nerveEquiv.symm PUnit.{u + 1}) ∧
      ¬ IsHomTerminal (nerve (Type u)) (nerveEquiv.symm (ULift.{u} Bool)) := by
  refine ⟨(isHomTerminal_nerve_iff_nonempty_isTerminal _).2 ⟨Types.isTerminalPUnit⟩, fun h => ?_⟩
  obtain ⟨hT⟩ := (isHomTerminal_nerve_iff_nonempty_isTerminal _).1 h
  have e := hT.hom_ext (Y := PUnit.{u + 1}) (TypeCat.ofHom fun _ => ULift.up true)
    (TypeCat.ofHom fun _ => ULift.up false)
  have e' := congrArg (fun f => (f PUnit.unit).down) e
  simp at e'

/-- Contractible, not only inhabited: in the nerve of the group with two elements every mapping
space has a vertex and no vertex is terminal, `Map(∗, ∗)` being two points. -/
theorem not_isHomTerminal_nerve_singleObj_zmod_two
    (x : (nerve (SingleObj (Multiplicative (ZMod 2)))) _⦋0⦌) :
    (∀ z : (nerve (SingleObj (Multiplicative (ZMod 2)))) _⦋0⦌,
        Nonempty ((homSpace (nerve (SingleObj (Multiplicative (ZMod 2)))) z x) _⦋0⦌)) ∧
      ¬ IsHomTerminal (nerve (SingleObj (Multiplicative (ZMod 2)))) x := by
  refine ⟨fun z => ?_, fun h => ?_⟩
  · obtain rfl : x = z := nerveEquiv.injective (Subsingleton.elim _ _)
    exact nonempty_homSpace_of_edge (Edge.id x)
  · obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective x
    obtain ⟨hT⟩ := (isHomTerminal_nerve_iff_nonempty_isTerminal y).1 h
    exact absurd (hT.hom_ext (show y ⟶ y from Multiplicative.ofAdd (0 : ZMod 2))
      (Multiplicative.ofAdd 1))
      (by decide : ¬ Multiplicative.ofAdd (0 : ZMod 2) = Multiplicative.ofAdd 1)

/-- Contractible, not only connected: the simplicial set of normalised `2`-cocycles with values
in `Bool` is a quasi-category whose mapping spaces have one vertex each, and its vertex is not
terminal. -/
theorem not_isHomTerminal_twoCocycles (v : (HigherCat.twoCocycles : SSet.{0}) _⦋0⦌) :
    (HigherCat.twoCocycles : SSet.{0}).Quasicategory ∧
      (∀ z : (HigherCat.twoCocycles : SSet.{0}) _⦋0⦌,
        Nonempty (Unique ((homSpace (HigherCat.twoCocycles : SSet.{0}) z v) _⦋0⦌))) ∧
        ¬ IsHomTerminal (HigherCat.twoCocycles : SSet.{0}) v :=
  ⟨HigherCat.quasicategory_twoCocycles,
    fun z => HigherCat.nonempty_unique_homSpace_twoCocycles_vertex z v,
    fun h => HigherCat.not_trivialFibrations_toUnit_homSpace_twoCocycles v v (h v)⟩

/-- A terminal vertex with a mapping space that is not discrete: every vertex of the
quasi-category of all normalised `2`-cochains with values in `Bool` is terminal, and `Map(v, v)`
has one vertex and more than one edge. -/
theorem isHomTerminal_twoCochains (v : HigherCat.twoCochains _⦋0⦌) :
    HigherCat.twoCochains.Quasicategory ∧ IsHomTerminal HigherCat.twoCochains v ∧
      ∃ e e' : (homSpace HigherCat.twoCochains v v) _⦋1⦌, e ≠ e' :=
  ⟨HigherCat.quasicategory_twoCochains,
    fun z => HigherCat.trivialFibrations_toUnit_homSpace_twoCochains z v,
    (HigherCat.exists_ne_edge_homSpace_twoCochains v v).2⟩

open Truncated in
/-- A terminal vertex of a quasi-category is a terminal object of its homotopy category. -/
theorem IsHomTerminal.nonempty_isTerminal_homotopyCategory {Q : SSet.{u}} [Quasicategory Q]
    {v : Q _⦋0⦌} (h : IsHomTerminal Q v) :
    Nonempty (IsTerminal
      (HomotopyCategory.mk v : ((truncation 2).obj Q).HomotopyCategory)) := by
  have := quasicategory₂_truncation (E := Q)
  let W : MorphismProperty ((truncation 2).obj Q).HomotopyCategory := fun a b f =>
    ∃ e : Truncated.Edge a.as.as b.as.as, f = HomotopyCategory.homMk e
  have : W.IsMultiplicative :=
    { id_mem := fun a => ⟨Truncated.Edge.id a.as.as, (HomotopyCategory.homMk_id _).symm⟩
      comp_mem := by
        rintro _ _ _ _ _ ⟨e₁, rfl⟩ ⟨e₂, rfl⟩
        obtain ⟨e₃, c⟩ := (Quasicategory₂.fill21 e₁ e₂).some
        exact ⟨e₃, HomotopyCategory.homMk_comp_homMk c⟩ }
  have hW : W = ⊤ := HomotopyCategory.morphismProperty_eq_top fun e => ⟨e, rfl⟩
  refine ⟨IsTerminal.ofUniqueHom
    (fun a => HomotopyCategory.homMk (h.nonempty_edge a.as.as).some.toTruncated) fun a f => ?_⟩
  obtain ⟨e, rfl⟩ : W f := hW ▸ trivial
  obtain ⟨D, ⟨cA⟩, ⟨cB⟩⟩ := exists_compStruct_of_trivialFibrations_toUnit_homSpace
    (h a.as.as) (h.nonempty_edge a.as.as).some (Edge.ofTruncated e)
  have hA := HomotopyCategory.homMk_comp_homMk cA.toTruncated
  have hB := HomotopyCategory.homMk_comp_homMk cB.toTruncated
  exact ((Category.id_comp _).symm.trans
    ((congrArg (· ≫ _) (HomotopyCategory.homMk_id _).symm).trans hA)).trans
    (hB.symm.trans ((congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans (Category.comp_id _)))

open Truncated in
/-- Uniqueness: two terminal vertices of a quasi-category are joined by an invertible edge. -/
theorem IsHomTerminal.exists_invStruct {Q : SSet.{u}} [Quasicategory Q] {v v' : Q _⦋0⦌}
    (h : IsHomTerminal Q v) (h' : IsHomTerminal Q v') :
    ∃ e : Edge v v', Nonempty e.InvStruct := by
  obtain ⟨t⟩ := h.nonempty_isTerminal_homotopyCategory
  obtain ⟨t'⟩ := h'.nonempty_isTerminal_homotopyCategory
  obtain ⟨e⟩ := h'.nonempty_edge v
  obtain ⟨e'⟩ := h.nonempty_edge v'
  exact ⟨e, nonempty_invStruct_of_isIso_homMk e
    ⟨⟨HomotopyCategory.homMk e'.toTruncated, t.hom_ext _ _, t'.hom_ext _ _⟩⟩⟩

/-! ### Cones as pairs of an object and a natural transformation -/

/-- The legs of a cone as a map `Δ¹ ⊗ K ⟶ X`, a natural transformation of diagrams. -/
noncomputable def AmbiBCSanity.legsHomotopy {K X : SSet.{u}} {p : K ⟶ X}
    (c : (coneSpace p) _⦋0⦌) : Δ[1] ⊗ K ⟶ X :=
  Δ[1] ◁ lift (𝟙 K) (const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫
    MonoidalClosed.uncurry (MonoidalClosed.uncurry (yonedaEquiv.symm (coneLegs c)))

open AmbiBCSanity

/-- Maps into the cone space, by the two ends of the map `Δ¹ ⊗ (K ⊗ Z) ⟶ X`. -/
theorem AmbiBCSanity.coneSpace_condition_iff {K X Z : SSet.{u}} (p : K ⟶ X)
    (H : (Δ[1] : SSet.{u}) ⊗ (K ⊗ Z) ⟶ X) (a : Z ⟶ X) :
    curry (curry H) ≫ lift ((ihom K).map (X.evVertex 0)) ((ihom K).map (X.evVertex 1)) =
        a ≫ lift (curry (snd K X ≫ X.toEHomStdSimplexZero))
          (const (diagramVertex (p ≫ X.toEHomStdSimplexZero))) ↔
      ((const (SSet.stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ Z) ≫ H =
          snd Δ[0] (K ⊗ Z) ≫ snd K Z ≫ a) ∧
        ((const (SSet.stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ Z) ≫ H =
          snd Δ[0] (K ⊗ Z) ≫ fst K Z ≫ p) := by
  have ep : (const (diagramVertex (p ≫ X.toEHomStdSimplexZero)) :
      Z ⟶ (ihom K).obj (sHom Δ[0] X)) = curry (curry (snd Δ[0] (K ⊗ Z) ≫ fst K Z ≫ p)) := by
    rw [const_diagramVertex, comp_toEHomStdSimplexZero]
    erw [← curry_natural_left]
    rw [whiskerLeft_snd_assoc]
    rfl
  have ea : a ≫ curry (snd K X ≫ X.toEHomStdSimplexZero) =
      curry (curry (snd Δ[0] (K ⊗ Z) ≫ snd K Z ≫ a)) := by
    rw [← curry_natural_left, whiskerLeft_snd_assoc, comp_toEHomStdSimplexZero]
    erw [← curry_natural_left]
    rw [whiskerLeft_snd_assoc]
    rfl
  constructor
  · intro h
    have h0 := congrArg (· ≫ fst _ _) h
    have h1 := congrArg (· ≫ snd _ _) h
    simp only [Category.assoc, lift_fst, lift_snd, comp_const] at h0 h1
    rw [curry_curry_comp_evVertex, ea] at h0
    rw [curry_curry_comp_evVertex, ep] at h1
    exact ⟨curry_injective (curry_injective h0), curry_injective (curry_injective h1)⟩
  · rintro ⟨h0, h1⟩
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst]
      rw [curry_curry_comp_evVertex, ea, h0]
    · simp only [Category.assoc, lift_snd, comp_const]
      rw [curry_curry_comp_evVertex, ep, h1]

/-- The legs of a cone are a natural transformation from the constant diagram at the apex to the
diagram. -/
theorem legsHomotopy_ends {K X : SSet.{u}} {p : K ⟶ X} (c : (coneSpace p) _⦋0⦌) :
    lift (const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 K) ≫ legsHomotopy c =
        const (coneApex c) ∧
      lift (const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 K) ≫ legsHomotopy c = p := by
  have hc : yonedaEquiv.symm c ≫ pullback.fst _ _ = yonedaEquiv.symm (coneLegs c) :=
    (yonedaEquiv_symm_comp _ _)
  have ha : yonedaEquiv.symm c ≫ pullback.snd _ _ = (const (coneApex c) : Δ[0] ⟶ X) :=
    (yonedaEquiv_symm_comp _ _).trans (yonedaEquiv_symm_zero _)
  obtain ⟨h0, h1⟩ := (AmbiBCSanity.coneSpace_condition_iff p
      (uncurry (uncurry (yonedaEquiv.symm (coneLegs c)))) (const (coneApex c))).1 (by
    erw [curry_uncurry, curry_uncurry, ← hc, ← ha]
    exact (Category.assoc _ _ _).trans
      ((_ ≫= pullback.condition).trans (Category.assoc _ _ _).symm))
  constructor
  · ext m k
    exact congrArg (fun φ => φ.app m ((SSet.stdSimplex.const 0 0 _), (k,
      (const (SSet.stdSimplex.obj₀Equiv.symm 0) : K ⟶ Δ[0]).app m k))) h0
  · ext m k
    exact congrArg (fun φ => φ.app m ((SSet.stdSimplex.const 0 0 _), (k,
      (const (SSet.stdSimplex.obj₀Equiv.symm 0) : K ⟶ Δ[0]).app m k))) h1

/-- The objects of the ∞-category of cones over `p` are exactly the pairs of an object `a` and a
natural transformation from the constant diagram at `a` to `p`: every such pair is the apex and
the legs of exactly one cone. -/
theorem existsUnique_cone {K X : SSet.{u}} (p : K ⟶ X) (a : X _⦋0⦌) (H : Δ[1] ⊗ K ⟶ X)
    (h₀ : lift (const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 K) ≫ H = const a)
    (h₁ : lift (const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 K) ≫ H = p) :
    ∃! c : (coneSpace p) _⦋0⦌, coneApex c = a ∧ legsHomotopy c = H := by
  have w : curry (curry (Δ[1] ◁ fst K (Δ[0] : SSet.{u}) ≫ H)) ≫
      lift ((ihom K).map (X.evVertex 0)) ((ihom K).map (X.evVertex 1)) =
      (const a : (Δ[0] : SSet.{u}) ⟶ X) ≫ lift (curry (snd K X ≫ X.toEHomStdSimplexZero))
        (const (diagramVertex (p ≫ X.toEHomStdSimplexZero))) :=
    (AmbiBCSanity.coneSpace_condition_iff p _ _).2
      ⟨by ext m ⟨t, k, z⟩; exact congrArg (fun φ => φ.app m k) h₀,
        by ext m ⟨t, k, z⟩; exact congrArg (fun φ => φ.app m k) h₁⟩
  have huniq : ∀ d : (coneSpace p) _⦋0⦌, coneApex d = a → legsHomotopy d = H →
      yonedaEquiv.symm d = pullback.lift _ _ w := by
    intro d ha hl
    apply pullback.hom_ext
    · refine (yonedaEquiv_symm_comp _ _).trans (Eq.trans ?_ (pullback.lift_fst _ _ _).symm)
      apply uncurry_injective
      apply uncurry_injective
      refine Eq.trans ?_ ((congrArg uncurry (uncurry_curry _)).trans (uncurry_curry _)).symm
      rw [← hl]
      ext m ⟨t, k, z⟩
      exact congrArg
        (fun z => (uncurry (uncurry (yonedaEquiv.symm (coneLegs d)))).app m (t, (k, z)))
        (SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _)
    · erw [pullback.lift_snd, yonedaEquiv_symm_comp, yonedaEquiv_symm_zero]
      exact congrArg const ha
  refine ⟨yonedaEquiv (pullback.lift _ _ w), ⟨?_, ?_⟩, fun d hd => ?_⟩
  · erw [coneApex, ← yonedaEquiv_comp, pullback.lift_snd, ← yonedaEquiv_symm_zero,
      Equiv.apply_symm_apply]
  · erw [legsHomotopy, coneLegs, ← yonedaEquiv_comp, pullback.lift_fst, Equiv.symm_apply_apply,
      uncurry_curry]
    ext m ⟨t, k⟩
    rfl
  · exact yonedaEquiv.symm.injective
      ((huniq d hd.1 hd.2).trans (Equiv.symm_apply_apply _ _).symm)

/-- Example: the edge `0 ⟶ 1` of the nerve of `0 < 1` is a cone with apex `0` over the diagram of
one object at `1`, and there is no cone with apex `1` over the one at `0`: legs go from the apex
to the diagram. -/
theorem cone_fin_two :
    (∃ c : (coneSpace (const (nerveEquiv.symm (1 : Fin 2)) :
        (Δ[0] : SSet.{0}) ⟶ nerve (Fin 2))) _⦋0⦌, coneApex c = nerveEquiv.symm 0) ∧
      ∀ c : (coneSpace (const (nerveEquiv.symm (0 : Fin 2)) :
        (Δ[0] : SSet.{0}) ⟶ nerve (Fin 2))) _⦋0⦌, coneApex c = nerveEquiv.symm 0 := by
  constructor
  · let e : Edge (X := nerve (Fin 2)) (nerveEquiv.symm 0) (nerveEquiv.symm 1) :=
      nerve.edgeMk (homOfLE (Fin.zero_le 1))
    obtain ⟨c, ⟨hc, -⟩, -⟩ := existsUnique_cone (const (nerveEquiv.symm (1 : Fin 2)))
      (nerveEquiv.symm (0 : Fin 2)) (fst (Δ[1] : SSet.{0}) Δ[0] ≫ yonedaEquiv.symm e.edge)
      (by rw [lift_fst_assoc, const_comp]; exact congrArg const (Edge.yonedaEquiv_symm_app_zero e))
      (by rw [lift_fst_assoc, const_comp]; exact congrArg const (Edge.yonedaEquiv_symm_app_one e))
    exact ⟨c, hc⟩
  · intro c
    obtain ⟨h₀, h₁⟩ := legsHomotopy_ends c
    obtain ⟨v, hv⟩ : ∃ v : (Δ[0] : SSet.{0}) _⦋0⦌, v = SSet.stdSimplex.obj₀Equiv.symm 0 := ⟨_, rfl⟩
    have hle := nerve_app_zero_le_app_one (lift (𝟙 _) (const v) ≫ legsHomotopy c)
    have e : ∀ i : Fin 2, (lift (𝟙 _) (const v) ≫ legsHomotopy c).app _
        (SSet.stdSimplex.obj₀Equiv.symm i) =
        (lift (const (SSet.stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ legsHomotopy c).app _ v :=
      fun i => congrArg ((legsHomotopy c).app _)
        (Prod.ext (const_app_vertex (SSet.stdSimplex.obj₀Equiv.symm i) v).symm
          (const_app_vertex v (SSet.stdSimplex.obj₀Equiv.symm i)))
    rw [e 0, e 1, h₀, h₁, const_app_vertex] at hle
    erw [const_app_vertex, Equiv.apply_symm_apply] at hle
    exact nerveEquiv.injective ((le_antisymm hle (Fin.zero_le _)).trans
      (Equiv.apply_symm_apply _ _).symm)

/-- In the nerve of a category the legs of the cone of a cone `s` of a functor are the morphisms
of `s`. -/
theorem legsHomotopy_vertexOf {C : Type u} [SmallCategory C] {J : Type u} [SmallCategory J]
    {P : J ⥤ C} (s : Cone P) (j : J) :
    coneApex (NerveConeConverse.vertexOf s) = nerveEquiv.symm s.pt ∧
      (legsHomotopy (NerveConeConverse.vertexOf s)).app _ (yonedaEquiv (𝟙 Δ[1]),
          (nerve J).σ 0 (nerveEquiv.symm j)) = ComposableArrows.mk₁ (s.π.app j) :=
  ⟨NerveConeConverse.coneApex_vertexOf s,
    Eq.trans rfl (NerveConeConverse.legEdgeAt_vertexOf s j)⟩

/-! ### Functors of ordinary categories: finite families, closed subsets of subspaces -/

/-- A square of edges in the nerve of a category is a pullback square exactly when its morphisms
form a pullback square of the category. -/
theorem isPullbackSquare_iff_isPullback_homEquiv {C : Type u} [SmallCategory C]
    {x'' x y'' y : (nerve C) _⦋0⦌} {f'' : Edge x'' y''} {g : Edge y'' y} {g'' : Edge x'' x}
    {f : Edge x y} {h : Edge x'' y} (τ₁ : Edge.CompStruct f'' g h) (τ₂ : Edge.CompStruct g'' f h) :
    IsPullbackSquare τ₁ τ₂ ↔ IsPullback (nerve.homEquiv g'') (nerve.homEquiv f'')
      (nerve.homEquiv f) (nerve.homEquiv g) := by
  have w := (nerve.homEquiv_comp τ₂).trans (nerve.homEquiv_comp τ₁).symm
  rw [← NerveFiberLegs.isPullbackSquare_nerve_iff _ _ w]
  have key {a b c a' b' c' : (nerve C) _⦋0⦌} {p : Edge a b} {q : Edge b c} {r : Edge a c}
      {p' : Edge a' b'} {q' : Edge b' c'} {r' : Edge a' c'} (σ : Edge.CompStruct p q r)
      (σ' : Edge.CompStruct p' q' r') (hp : p.edge = p'.edge) (hq : q.edge = q'.edge) :
      σ.simplex = σ'.simplex :=
    NervePushout.nerve_eq_of_δ (σ.d₂.trans (hp.trans σ'.d₂.symm)) (σ.d₀.trans (hq.trans σ'.d₀.symm))
  exact NerveSquare.isPullbackSquare_congr
    (key _ _ (NervePushout.edge_mk₁ f'') (NervePushout.edge_mk₁ g))
    (key _ _ (NervePushout.edge_mk₁ g'') (NervePushout.edge_mk₁ f))

/-- For a functor `F` of ordinary categories: its nerve is a Beck–Chevalley fibration when
morphisms of the base have Cartesian and coCartesian lifts, and coCartesian morphisms over one side
of a pullback square restrict along Cartesian ones to coCartesian morphisms over the opposite side.
-/
theorem isBeckChevalleyFibration_nerveMap_iff {E B : Type u} [SmallCategory E] [SmallCategory B]
    (F : E ⥤ B) : IsBeckChevalleyFibration (nerveMap F) ↔
      (∀ (c : E) {x : B} (s : x ⟶ F.obj c), ∃ (e : E) (φ : e ⟶ c) (h : F.obj e = x),
        F.map φ = eqToHom h ≫ s ∧ IsCartesianEdge (nerveMap F) (ComposableArrows.mk₁ φ)) ∧
      (∀ (c : E) {x : B} (s : F.obj c ⟶ x), ∃ (e : E) (φ : c ⟶ e) (h : x = F.obj e),
        F.map φ = s ≫ eqToHom h ∧ IsCocartesianEdge (nerveMap F) (ComposableArrows.mk₁ φ)) ∧
      ∀ ⦃c'' c d e : E⦄ (a : c'' ⟶ c) (b' : c ⟶ d) (b : c'' ⟶ e) (a' : e ⟶ d), a ≫ b' = b ≫ a' →
        IsPullback (F.map a) (F.map b) (F.map b') (F.map a') →
        IsCartesianEdge (nerveMap F) (ComposableArrows.mk₁ a) →
        IsCartesianEdge (nerveMap F) (ComposableArrows.mk₁ a') →
        IsCocartesianEdge (nerveMap F) (ComposableArrows.mk₁ b') →
        IsCocartesianEdge (nerveMap F) (ComposableArrows.mk₁ b) :=
  ComplementaryLemmas.isBeckChevalleyFibrationFor_nerveMap_iff F
    fun _ _ _ _ _ _ _ _ _ => isPullbackSquare_iff_isPullback_homEquiv

/-- Example: families of objects of `V` indexed by finite sets, over the category of finite sets.
Along a map of finite sets a family is restricted by composition, and extended by the coproducts
over the fibres. -/
theorem isBeckChevalleyFibration_finiteFamily (V : Type u) [SmallCategory V]
    [HasFiniteCoproducts V] :
    IsBeckChevalleyFibration (nerveMap (ComplementaryLemmas.FiniteFamily.baseFunctor V)) :=
  ComplementaryLemmas.FiniteFamily.isBeckChevalleyFibrationFor_baseFunctor V
    fun _ _ _ _ _ _ _ _ _ => isPullbackSquare_iff_isPullback_homEquiv

namespace AmbiBCSanity

section Order

variable {E B : Type u} [Preorder E] [Preorder B] (F : E ⥤ B) {x y : E} (φ : x ⟶ y)

/-- For ordered sets `x ≤ y` is Cartesian when `x` is the largest element below `y` among
those with image below that of `x`. -/
theorem isCartesianEdge_iff_le : IsCartesianEdge (nerveMap F) (ComposableArrows.mk₁ φ) ↔
    ∀ z ≤ y, F.obj z ≤ F.obj x → z ≤ x := by
  rw [SatakeTheory.isCartesianEdge_nerveMap_mk₁_iff]
  exact ⟨fun H z h w => leOfHom (H (homOfLE h) (homOfLE w) (Subsingleton.elim _ _)).choose,
    fun H z g w _ => ⟨homOfLE (H z (leOfHom g) (leOfHom w)), ⟨Subsingleton.elim _ _,
      Subsingleton.elim _ _⟩, fun _ _ => Subsingleton.elim _ _⟩⟩

/-- Dually `x ≤ y` is coCartesian when `y` is the smallest element above `x` among those
with image above that of `y`. -/
theorem isCocartesianEdge_iff_le : IsCocartesianEdge (nerveMap F) (ComposableArrows.mk₁ φ) ↔
    ∀ z ≥ x, F.obj y ≤ F.obj z → y ≤ z := by
  rw [ComplementaryLemmas.isCocartesianEdge_nerveMap_iff]
  exact ⟨fun H z h w => leOfHom (H (homOfLE h) (homOfLE w) (Subsingleton.elim _ _)).choose,
    fun H z g w _ => ⟨homOfLE (H z (leOfHom g) (leOfHom w)), ⟨Subsingleton.elim _ _,
      Subsingleton.elim _ _⟩, fun _ _ => Subsingleton.elim _ _⟩⟩

end Order

/-- The pullbacks in an ordered set with infima are the infima. -/
theorem isPullback_iff_inf_le {L : Type u} [SemilatticeInf L] {p x y d : L}
    (f : p ⟶ x) (g : p ⟶ y) (h : x ⟶ d) (k : y ⟶ d) : IsPullback f g h k ↔ x ⊓ y ≤ p :=
  ⟨fun H => leOfHom (H.lift (homOfLE inf_le_left) (homOfLE inf_le_right) (Subsingleton.elim _ _)),
    fun H => ⟨⟨Subsingleton.elim _ _⟩, ⟨PullbackCone.isLimitAux' _ fun s =>
      ⟨homOfLE ((le_inf (leOfHom s.fst) (leOfHom s.snd)).trans H), Subsingleton.elim _ _,
        Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩⟩⟩⟩

/-- Pairs of a subspace of a topological space and a closed subset of the subspace. -/
abbrev ClosedSubset (X : Type u) [TopologicalSpace X] : Type u :=
  {p : Set X × Set X // p.2 ⊆ p.1 ∧ p.1 ∩ closure p.2 ⊆ p.2}

/-- The subspace in which a closed subset lies. -/
def subspace (X : Type u) [TopologicalSpace X] : ClosedSubset X ⥤ Set X :=
  Monotone.functor (f := fun p : ClosedSubset X => p.1.1) fun _ _ h => h.1

end AmbiBCSanity

open AmbiBCSanity

/-- Closed subsets of subspaces of `X` have Cartesian lifts, their restrictions to smaller
subspaces, and coCartesian lifts, their closures in larger ones. -/
theorem exists_lift_subspace (X : Type u) [TopologicalSpace X] :
    (∀ (c : ClosedSubset X) {x : Set X} (s : x ⟶ (subspace X).obj c),
      ∃ (e : ClosedSubset X) (φ : e ⟶ c) (h : (subspace X).obj e = x),
        (subspace X).map φ = eqToHom h ≫ s ∧
          IsCartesianEdge (nerveMap (subspace X)) (ComposableArrows.mk₁ φ)) ∧
    ∀ (c : ClosedSubset X) {x : Set X} (s : (subspace X).obj c ⟶ x),
      ∃ (e : ClosedSubset X) (φ : c ⟶ e) (h : x = (subspace X).obj e),
        (subspace X).map φ = s ≫ eqToHom h ∧
          IsCocartesianEdge (nerveMap (subspace X)) (ComposableArrows.mk₁ φ) := by
  refine ⟨fun c x s => ?_, fun c x s => ?_⟩
  · have hs : x ⊆ c.1.1 := leOfHom s
    exact ⟨⟨(x, x ∩ c.1.2), Set.inter_subset_left, fun t ht => ⟨ht.1, c.2.2 ⟨hs ht.1,
      closure_mono Set.inter_subset_right ht.2⟩⟩⟩, homOfLE ⟨hs, Set.inter_subset_right⟩, rfl,
      Subsingleton.elim _ _, (isCartesianEdge_iff_le _ _).2 fun z hz h => ⟨h, fun t ht =>
        ⟨h (z.2.1 ht), hz.2 ht⟩⟩⟩
  · have hs : c.1.1 ⊆ x := leOfHom s
    exact ⟨⟨(x, x ∩ closure c.1.2), Set.inter_subset_left, fun t ht => ⟨ht.1,
      closure_minimal Set.inter_subset_right isClosed_closure ht.2⟩⟩, homOfLE ⟨hs, fun t ht =>
        ⟨hs (c.2.1 ht), subset_closure ht⟩⟩, rfl, Subsingleton.elim _ _,
      (isCocartesianEdge_iff_le _ _).2 fun z hz h => ⟨h, fun t ht =>
        z.2.2 ⟨h ht.1, closure_mono hz.2 ht.2⟩⟩⟩

/-- The base change condition does not follow from the lifts: for closed subsets of subspaces of
`X` it says that closures commute with restriction, and holds for discrete `X` alone. -/
theorem isBeckChevalleyFibration_subspace_iff (X : Type u) [TopologicalSpace X] :
    IsBeckChevalleyFibration (nerveMap (subspace X)) ↔ DiscreteTopology X := by
  rw [isBeckChevalleyFibration_nerveMap_iff, discreteTopology_iff_forall_isClosed]
  refine ⟨fun H S => ?_, fun H => ⟨(exists_lift_subspace X).1, (exists_lift_subspace X).2,
    fun c'' c d e a b' b a' _ hp ha _ hb' => ?_⟩⟩
  · have hS : Sᶜ ∩ closure S ⊆ (∅ : Set X) :=
      ((isCocartesianEdge_iff_le _ _).1 (H.2.2
        (c'' := ⟨(∅, ∅), by simp⟩) (c := ⟨(S, S), by simp⟩) (d := ⟨(Set.univ, closure S), by simp⟩)
        (e := ⟨(Sᶜ, Sᶜ ∩ closure S), by simp, fun t ht => ⟨ht.1, closure_minimal
          Set.inter_subset_right isClosed_closure ht.2⟩⟩)
        (homOfLE (by simp)) (homOfLE ⟨Set.subset_univ S, subset_closure⟩) (homOfLE (by simp))
        (homOfLE ⟨Set.subset_univ _, Set.inter_subset_right⟩) (Subsingleton.elim _ _)
        ((isPullback_iff_inf_le _ _ _ _).2 (Set.inter_compl_self S).le)
        ((isCartesianEdge_iff_le _ _).2 fun z _ h => ⟨h, z.2.1.trans h⟩)
        ((isCartesianEdge_iff_le _ _).2 fun z hz h => ⟨h, fun t ht => ⟨h (z.2.1 ht), hz.2 ht⟩⟩)
        ((isCocartesianEdge_iff_le _ _).2 fun z hz h => ⟨h, fun t ht =>
          z.2.2 ⟨h trivial, closure_mono hz.2 ht⟩⟩))
        ⟨(Sᶜ, ∅), by simp⟩ (by simp) le_rfl).2
    exact closure_subset_iff_isClosed.1 fun t ht => not_not.1 fun h => hS ⟨h, ht⟩
  · rw [isCartesianEdge_iff_le] at ha
    rw [isCocartesianEdge_iff_le] at hb' ⊢
    rw [isPullback_iff_inf_le] at hp
    have hcl (A C : Set X) : A ∩ closure C ⊆ C := fun t ht => (H C).closure_eq ▸ ht.2
    refine fun z hz h => ⟨h, fun t ht => hz.2 ?_⟩
    have hc : t ∈ c.1.2 := (hb' ⟨(d.1.1, c.1.2), c.2.1.trans (leOfHom b').1, hcl _ _⟩
      ⟨(leOfHom b').1, le_rfl⟩ le_rfl).2 ((leOfHom a').2 ht)
    exact (ha ⟨(c''.1.1, c''.1.1 ∩ c.1.2), Set.inter_subset_left, hcl _ _⟩
      ⟨(leOfHom a).1, Set.inter_subset_right⟩ le_rfl).2 ⟨hp ⟨c.2.1 hc, e.2.1 ht⟩, hc⟩

end SSet
