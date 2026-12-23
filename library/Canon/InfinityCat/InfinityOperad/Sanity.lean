import Canon.InfinityCat.InfinityOperad
import Canon.AlgebraicTopology.Quasicategory.Operad.MoritaCategory.Sanity
import Canon.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Basic.Sanity
import Canon.Lemmas.FoundationalLemmas.InfinityOperad.ArityTwo
import Canon.Lemmas.FoundationalLemmas.InfinityOperad.Components
import Canon.Lemmas.FoundationalLemmas.InfinityOperad.ConstantFamilies
import Canon.Lemmas.FoundationalLemmas.InfinityOperad.Doubled
import Canon.Lemmas.FoundationalLemmas.InfinityOperad.ExtraFinal
import Canon.Lemmas.FoundationalLemmas.InfinityOperad.NoColours
import Canon.Lemmas.FoundationalLemmas.InfinityOperad.ProductWitness
import Canon.Lemmas.FoundationalLemmas.InfinityOperad.SegalWitness
import Canon.Lemmas.FoundationalLemmas.InfinityOperad.SharedLabel
import Canon.Lemmas.FoundationalLemmas.InfinityOperad.SurjectiveFromThree
import Canon.Lemmas.InfinityCat.JoinFamiliesOperad
import Canon.Lemmas.InfinityCat.NFinOperad
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.ZMod.Basic

/-!
# Tests of ∞-operads

* Relative products. Relative to an identity map every family of edges exhibits its vertex as a
  relative product. The condition is a lifting property in all dimensions: relative to the
  inclusion of the boundary of the 2-simplex, the last vertex is not the relative product of the
  empty family, although all the lifting problems of the lowest dimension can be solved. The
  lifts have to fit together: in a group with two elements two identities exhibit no product.
  An identity exhibits a product of one factor, also in a monoid that is no group.
* The commutative ∞-operad: `N(Fin_*)` over itself is an ∞-operad.
* A criterion. For a class `W` of pointed maps containing the identities, the simplicial subset
  of `N(Fin_*)` of the simplices with all arrows in `W` is an ∞-operad exactly when `W` is closed
  under composition, contains the inert maps, can be cancelled along them, and contains a map
  into `⟨n⟩` as soon as it contains its composites with the maps `ρⁱ`. So the inert maps form an
  ∞-operad, the trivial one. The maps under which only the base point goes to the base point do
  not: the inert map `⟨1⟩ → ⟨0⟩` has no lift. The inert maps together with the maps out of `⟨0⟩`
  do not either: all three conditions hold but the simplicial subset is not an ∞-category.
  The maps that are inert or send everything to the base point do not: only the second
  condition fails.
* CoCartesian lifts. The surjections that are inert or start at three points are not an
  ∞-operad: inert maps lift, coCartesianly over the maps `ρ^i`, but not over all inert maps.
* Colours. The families of truth values with all members equal satisfy everything except that
  the pair of the colours `false` and `true` is not realised, so they are not an ∞-operad.
* Joint lifts. The surjections with one label shared by all points of the target lift every
  family of colours componentwise, but not jointly, and are not an ∞-operad.
* The empty family. With a final object adjoined over `⟨0⟩` the pointed finite sets satisfy the
  second condition for all non-empty families, not for the empty one, and are not an ∞-operad.
* Maps into products. In an ∞-operad, over a map `f` of `Fin_*`, an edge into an object over
  `⟨n⟩` with prescribed components along the coCartesian edges over the `ρⁱ` exists, and two
  edges with the same components are homotopic: the second condition on components of the
  mapping spaces. So an object over `⟨n⟩` is determined by its colours.
* The associative ∞-operad is an ∞-operad.
* All dimensions matter, also where the mapping spaces are not discrete: the product of
  `N(Fin_*)` with a space `K(ℤ/2, 4)` solves the lifting problems of the two lowest dimensions
  and is not an ∞-operad.
* Invariance. Two isomorphic copies of every pointed finite set form an ∞-operad: the object of
  a family of colours is unique up to equivalence only.
* Every arity. Neither the maps that are inert or end at a pointed set of at most two points,
  nor the full simplicial subset of `⟨0⟩`, `⟨1⟩` and `⟨2⟩`, is an ∞-operad: the second and the
  third condition concern families of all sizes.
* No colours. A single vertex over `⟨0⟩` is an ∞-operad; fibres may be empty.
* A symmetric monoidal poset. For a join-semilattice `L` with a least element, the nerve of
  the category of finite families of elements of `L` is an ∞-operad over `N(Fin_*)`, with the
  elements of `L` as colours and an operation from `(x_1, …, x_n)` to `y` exactly when all
  `x_i ≤ y`. For `a < b` the unary operation from `a` to `b` is not invertible, lies over
  `ρ^1` and is not a relative product: the edges in the second condition have to be coCartesian.
* An ∞-operad has a vertex over `⟨0⟩`, so that neither the empty simplicial set nor a single
  vertex over `⟨1⟩` is one; its map to `N(Fin_*)` is an inner fibration.
* A map to `N(Fin_*)` is an ∞-operad exactly when the corresponding map to the other nerve
  `N(Fin∗)` of pointed finite sets in the library is one in the sense of
  `SSet.IsInfinityOperad`.
-/

namespace InfinityCat

universe u

open CategoryTheory SSet Simplicial Opposite

/-! ### Relative products -/

/-- Relative products are the relative limits of discrete diagrams of the library. -/
theorem isRelativeProduct_iff_isDiscreteRelativeLimit {O S : SSet.{u}} (p : O ⟶ S) (x : O _⦋0⦌)
    {n : ℕ} (e : Fin n → O _⦋1⦌) :
    IsRelativeProduct p x e ↔ SSet.IsDiscreteRelativeLimit p x e :=
  Iff.rfl

/-- Relative to an identity map every family of edges exhibits a relative product: the lifting
problems are solved by the simplices of the base. -/
theorem isRelativeProduct_id {X : SSet.{u}} (x : X _⦋0⦌) {n : ℕ} (e : Fin n → X _⦋1⦌) :
    IsRelativeProduct (𝟙 X) x e :=
  fun _ _ _ τ₀ τ _ _ _ h₀ hσ hτ => ⟨τ₀, h₀.trans (Category.comp_id _), Category.comp_id _,
    fun i => ⟨τ i, (hσ i).trans (Category.comp_id _), Category.comp_id _, hτ i⟩⟩

/-- The lifting problems of higher dimension matter. Relative to the inclusion of the boundary of
the 2-simplex into the 2-simplex, the last vertex is not the relative product of the empty
family, that is, it is not a final object relative to the inclusion: the boundary itself, which
ends at this vertex and lies over the 2-simplex, cannot be filled. Every lifting problem of the
lowest dimension can be solved, since all edges of the 2-simplex lie in its boundary. -/
theorem not_isRelativeProduct_boundary_ι (x : (∂Δ[2] : SSet.{u}) _⦋0⦌)
    (hx : x.1 = stdSimplex.obj₀Equiv.symm (Fin.last 2)) :
    ¬ IsRelativeProduct (∂Δ[2] : (Δ[2] : SSet.{u}).Subcomplex).ι x
      (Fin.elim0 : Fin 0 → (∂Δ[2] : SSet.{u}) _⦋1⦌) := fun h => by
  obtain ⟨ω, -, hω, -⟩ := h 1 (𝟙 _) Fin.elim0 (𝟙 _) Fin.elim0
    (fun v hv => Subtype.ext (hv.trans hx.symm)) (fun i => i.elim0) (fun i => i.elim0)
    ((Category.comp_id _).trans (Category.id_comp _).symm) (fun i => i.elim0) (fun i => i.elim0)
  have : IsSplitEpi (∂Δ[2] : (Δ[2] : SSet.{u}).Subcomplex).ι := IsSplitEpi.mk' ⟨ω, hω⟩
  exact (boundary_lt_top.{u} 2).ne
    ((Subfunctor.range_ι _).symm.trans (Subcomplex.range_eq_top _))

/-- The lifts into the factors have to come from one map into the product: in the nerve of the
group with two elements, over the point, two identities do not exhibit the object as its own
square, as the pair of the two elements comes from no element. -/
theorem not_isRelativeProduct_nerve_group :
    ¬ IsRelativeProduct
      (Limits.terminal.from (nerve (SingleObj (Multiplicative (ZMod 2)))))
      (ComposableArrows.mk₀ (SingleObj.star _))
      (fun _ : Fin 2 => ComposableArrows.mk₁ (𝟙 (SingleObj.star (Multiplicative (ZMod 2))))) :=
  fun h => by
  have hpt : ∀ (m : ℕ) (a b : (⊤_ SSet.{0}) _⦋m⦌), a = b := fun m a b =>
    SSet.yonedaEquiv.symm.injective (Limits.terminal.hom_ext _ _)
  let g : Fin 2 → (nerve (SingleObj (Multiplicative (ZMod 2)))) _⦋1⦌ := fun i =>
    ComposableArrows.mk₁ (X₀ := SingleObj.star _) (X₁ := SingleObj.star _)
      (Multiplicative.ofAdd (i.val : ZMod 2))
  let t := (Limits.terminal.from (nerve (SingleObj (Multiplicative (ZMod 2))))).app (op ⦋2⦌)
    (ComposableArrows.mk₂ (𝟙 (SingleObj.star _)) (𝟙 (SingleObj.star _)))
  obtain ⟨f, -, -, -, hT⟩ := FoundationalLemmas.InfinityOperad.exists_edge_of_components h
    (fun _ => ComposableArrows.ext₀ rfl) (y := ComposableArrows.mk₀ (SingleObj.star _))
    ((Limits.terminal.from (nerve (SingleObj (Multiplicative (ZMod 2))))).app _ (g 0))
    (hpt 0 _ _) (hpt 0 _ _) g (fun _ => ComposableArrows.ext₀ rfl)
    (fun _ => ComposableArrows.ext₀ rfl) (fun _ => t)
    (fun _ => hpt 1 _ _) (fun _ => hpt 1 _ _) (fun _ => hpt 1 _ _)
  have hg : ∀ i, g i = f := fun i => by
    obtain ⟨T, h₂, h₀, h₁, -⟩ := hT i
    obtain ⟨a, b, c, u, v, rfl⟩ := ComposableArrows.mk₂_surjective T
    rw [nerve.δ₂_mk₂_eq] at h₂
    rw [nerve.δ₀_mk₂_eq] at h₀
    rw [nerve.δ₁_mk₂_eq] at h₁
    obtain ⟨rfl, rfl, hv⟩ := (mk₁_eq_mk₁_iff _ _).1 h₀
    simp only [eqToHom_refl, Category.comp_id] at hv
    rw [← h₁, ← h₂, hv, Category.comp_id]
  obtain ⟨_, _, h01⟩ := (mk₁_eq_mk₁_iff _ _).1 ((hg 0).trans (hg 1).symm)
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at h01
  exact absurd (show Multiplicative.ofAdd (0 : ZMod 2) = Multiplicative.ofAdd 1 by
    simpa using h01) (by decide)

/-! ### Examples of ∞-operads -/

/-- The commutative ∞-operad: `N(Fin_*)` over itself is an ∞-operad. -/
theorem isInfinityOperad_comm : IsInfinityOperad (𝟙 NFin.{u}) :=
  ⟨inferInstanceAs (Quasicategory (nerve FinPtd.{u})),
    fun _ g _ hg => ⟨g, hg, rfl, isCoCartesianEdge_id g⟩,
    fun _ x e _ _ => isRelativeProduct_id x e,
    fun n _ hc => ⟨NFin.pt n, fun i => (NFin.rho n i).edge, rfl, fun i =>
      ⟨(NFin.rho n i).src_eq, (NFin.rho n i).tgt_eq.trans (hc i).symm, rfl,
        isCoCartesianEdge_id _⟩⟩⟩

/-- The ∞-operads among the simplicial subsets of `N(Fin_*)` cut out by a class of maps. Let `W`
be a class of pointed maps containing the identities. The simplicial subset `NFin.arrows W` of
the simplices with all arrows in `W` is an ∞-operad exactly when `W` is closed under composition
(the subset is an ∞-category), contains the inert maps, can be cancelled along them (`f` inert
and `f ≫ g ∈ W` give `g ∈ W`: the inert maps are coCartesian), and satisfies the Segal condition
(a map into `⟨n⟩` is in `W` as soon as its composites with the maps `ρⁱ : ⟨n⟩ → ⟨1⟩` are). -/
theorem isInfinityOperad_arrows_iff (W : MorphismProperty FinPtd.{u})
    (hid : ∀ a : FinPtd.{u}, W (𝟙 a)) :
    IsInfinityOperad (NFin.arrows W).ι ↔
      (∀ {a b c : FinPtd.{u}} (f : a ⟶ b) (g : b ⟶ c), W f → W g → W (f ≫ g)) ∧
      (∀ {a b : FinPtd.{u}} (f : a ⟶ b), FinPtd.IsInert f → W f) ∧
      (∀ {a b c : FinPtd.{u}} (f : a ⟶ b) (g : b ⟶ c), FinPtd.IsInert f → W (f ≫ g) → W g) ∧
      ∀ {a : FinPtd.{u}} {n : ℕ} (f : a ⟶ FinPtd.of n),
        (∀ i, W (f ≫ FinPtd.rho n i)) → W f :=
  and_congr (NFin.arrows.quasicategory_iff hid) (NFin.arrows.conditions_iff hid)

/-- The trivial ∞-operad `Triv^⊗`: the inert maps form an ∞-operad. -/
theorem isInfinityOperad_triv :
    IsInfinityOperad (NFin.arrows.{u} fun _ _ f => FinPtd.IsInert f).ι :=
  (isInfinityOperad_arrows_iff _ FinPtd.IsInert.id).2
    ⟨fun _ _ hf hg => hf.comp hg, fun _ h => h, fun _ _ hf hfg => hf.of_comp hfg,
      fun _ h => FinPtd.IsInert.of_comp_rho h⟩

/-- The maps under which only the base point goes to the base point do not form an ∞-operad: the
inert map `⟨1⟩ → ⟨0⟩` is not among them, so it has no lift. -/
theorem not_isInfinityOperad_arrows_active :
    ¬ IsInfinityOperad (NFin.arrows.{u} fun _ _ f => ∀ i, f i ≠ none).ι := fun h => by
  obtain ⟨-, hin, -⟩ := (isInfinityOperad_arrows_iff _ fun _ _ hi => Option.some_ne_none _ hi).1 h
  exact @hin (FinPtd.of 1) (FinPtd.of 0) (fun _ => none) (fun j => j.elim0) 0 rfl

/-- That the source be an ∞-category matters. The inert maps together with the maps out of `⟨0⟩`
contain the inert maps as coCartesian edges, satisfy the Segal condition and every family of
colours has a product, but they do not form an ∞-operad: the maps `⟨1⟩ → ⟨0⟩` and `⟨0⟩ → ⟨1⟩`
have no composite. -/
theorem not_isInfinityOperad_arrows_inertOrFromZero :
    ¬ IsInfinityOperad (NFin.arrows FinPtd.inertOrFromZero.{u}).ι := fun h =>
  FinPtd.not_inertOrFromZero_comp
    ((isInfinityOperad_arrows_iff _ fun a => Or.inl (FinPtd.IsInert.id a)).1 h).1

/-- The ∞-operad without colours: a single vertex over `⟨0⟩`. The fibres over `⟨n⟩` for `n ≥ 1`
are empty. -/
theorem isInfinityOperad_noColours :
    IsInfinityOperad (SSet.const (NFin.pt 0) : (Δ[0] : SSet.{u}) ⟶ NFin.{u}) :=
  FoundationalLemmas.InfinityOperad.isInfinityOperad_noColours

/-! ### The ∞-operad of a join-semilattice -/

/-- Relative products in the nerve of a category. Let `P : D ⥤ E` be a functor and `f i` a family
of morphisms of `D` out of an object `x` such that a morphism to `x` over a morphism `β` of `E`
is the same as a family of morphisms to the targets of the `f i` over the composites of `β` with
the images of the `f i`. Then the edges of the `f i` exhibit the vertex of `x` as a product of
their targets relative to the map of nerves of `P`. -/
theorem isRelativeProduct_nerveMap {D E : Type} [Category.{0} D] [Category.{0} E] (P : D ⥤ E)
    {n : ℕ} {x : D} {X : Fin n → D} (f : ∀ i, x ⟶ X i)
    (hf : ∀ (y : D) (β : P.obj y ⟶ P.obj x) (g : ∀ i, y ⟶ X i),
      (∀ i, P.map (g i) = β ≫ P.map (f i)) → ∃! h : y ⟶ x, P.map h = β ∧ ∀ i, h ≫ f i = g i) :
    IsRelativeProduct (nerveMap P) (ComposableArrows.mk₀ x : (nerve D) _⦋0⦌)
      fun i => (ComposableArrows.mk₁ (f i) : (nerve D) _⦋1⦌) := by
  intro k ω₀ σ τ₀ τ h₁ h₂ h₃ h₄ h₅ h₆
  obtain ⟨ω, hω₁, hω₂, hω₃⟩ := MoritaDegenerate.isDiscreteRelativeLimit_nerve P f hf k ω₀ σ
    (τ₀ ≫ MoritaDegenerate.up _) (fun i => τ i ≫ MoritaDegenerate.up _) h₁ h₂ h₃
    (by rw [← Category.assoc, h₄, Category.assoc])
    (fun i => by rw [← Category.assoc, h₅ i, Category.assoc])
    (fun i => by rw [← Category.assoc, h₆ i])
  refine ⟨ω, hω₁, MoritaDegenerate.up_cancel (by rw [Category.assoc]; exact hω₂), fun i => ?_⟩
  obtain ⟨σ', h₁', h₂', h₃'⟩ := hω₃ i
  exact ⟨σ', h₁', MoritaDegenerate.up_cancel (by rw [Category.assoc]; exact h₂'), h₃'⟩

/-- An identity exhibits an object as a product of itself, relative to the point, also where other
arrows into it cannot be lifted: in the monoid of natural numbers under multiplication every
number factors through `1`, though not through `0`. The horns have to end with the given edges. -/
theorem isRelativeProduct_nerve_monoid :
    IsRelativeProduct (nerveMap (Functor.star (SingleObj ℕ)))
      (ComposableArrows.mk₀ (SingleObj.star ℕ) : (nerve (SingleObj ℕ)) _⦋0⦌)
      fun _ : Fin 1 =>
        (ComposableArrows.mk₁ (𝟙 (SingleObj.star ℕ)) : (nerve (SingleObj ℕ)) _⦋1⦌) :=
  isRelativeProduct_nerveMap (Functor.star (SingleObj ℕ)) (fun _ => 𝟙 _) fun _ _ g _ =>
    ⟨g 0, ⟨Subsingleton.elim _ _, fun i => (Category.comp_id _).trans
      (congrArg g (Subsingleton.elim (0 : Fin 1) i))⟩,
      fun h hh => (Category.comp_id h).symm.trans (hh.2 0)⟩

/-- A unary arrow that is not invertible is not a relative product. For elements `a ≤ b` of a
preorder with `b ≰ a`, the edge of the inequality between the one-member families, which lies
over the map `ρ^1` from `⟨1⟩` to `⟨1⟩`, does not exhibit the family of `a` as the product of
the family of `b` relative to pointed finite sets: the identity of the family of `b` does not
factor through it. -/
theorem not_isRelativeProduct_pointHom {L : Type} [Preorder L] {a b : L} (hab : a ≤ b)
    (hba : ¬ b ≤ a) :
    ¬ IsRelativeProduct (JoinFam.proj L)
      (ComposableArrows.mk₀ (JoinFam.point a) : (nerve (JoinFam L)) _⦋0⦌)
      fun _ : Fin 1 =>
        (ComposableArrows.mk₁ (JoinFam.pointHom hab) : (nerve (JoinFam L)) _⦋1⦌) := by
  intro H
  let z : (nerve (JoinFam L)) _⦋1⦌ := ComposableArrows.mk₁ (JoinFam.zeroHom b a)
  let f : (nerve (JoinFam L)) _⦋1⦌ := ComposableArrows.mk₁ (JoinFam.pointHom hab)
  let g : (nerve (JoinFam L)) _⦋1⦌ := ComposableArrows.mk₁ (𝟙 (JoinFam.point b))
  let t₀ : NFin.{0} _⦋1⦌ := ComposableArrows.mk₁ (𝟙 (FinPtd.of.{0} 1))
  let t : NFin.{0} _⦋2⦌ := ComposableArrows.mk₂ (𝟙 (FinPtd.of.{0} 1)) (𝟙 (FinPtd.of.{0} 1))
  have hgf : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm g =
      stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm f :=
    (stdSimplex_δ_comp_yonedaEquiv_symm 0 g).trans ((congrArg SSet.yonedaEquiv.symm
      ((JoinFam.δ_zero_mk₁ _).trans (JoinFam.δ_zero_mk₁ _).symm)).trans
        (stdSimplex_δ_comp_yonedaEquiv_symm 0 f).symm)
  obtain ⟨σ, hσ₀, hσ₁⟩ : ∃ σ : (Λ[2, 2] : SSet.{0}) ⟶ nerve (JoinFam L),
      horn₂₂.ι₀₂ ≫ σ = SSet.yonedaEquiv.symm g ∧ horn₂₂.ι₁₂ ≫ σ = SSet.yonedaEquiv.symm f :=
    ⟨horn₂₂.isPushout.desc _ _ hgf, horn₂₂.isPushout.inl_desc _ _ _,
      horn₂₂.isPushout.inr_desc _ _ _⟩
  have hb : ∀ i : Fin 2, boundary.ι i ≫ ∂Δ[1].ι ≫ SSet.yonedaEquiv.symm z =
      SSet.yonedaEquiv.symm ((nerve (JoinFam L)).δ i z) := fun i =>
    (boundary.ι_ι_assoc i _).trans (stdSimplex_δ_comp_yonedaEquiv_symm i z)
  have c1 : ∀ v : (∂Δ[1] : SSet.{0}) _⦋0⦌, v.1 = stdSimplex.obj₀Equiv.symm (Fin.last 1) →
      (∂Δ[1].ι ≫ SSet.yonedaEquiv.symm z).app _ v = ComposableArrows.mk₀ (JoinFam.point a) := by
    intro v hv
    change (SSet.yonedaEquiv.symm z).app _ v.1 = _
    rw [hv]
    exact ComposableArrows.ext₀ rfl
  have c2 : ∀ _ : Fin 1, σ.app _ (horn.edge 2 (Fin.last 2) (Fin.last 1).castSucc (Fin.last 2)
      (Fin.le_last _) (by
        rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]
        exact Finset.card_le_two.trans (by omega))) = f := by
    intro _
    have he : horn.edge.{0} 2 (Fin.last 2) (Fin.last 1).castSucc (Fin.last 2) (Fin.le_last _) (by
        rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]
        exact Finset.card_le_two.trans (by omega)) = SSet.yonedaEquiv horn₂₂.ι₁₂ := by
      rw [horn.yonedaEquiv_ι]
      apply Subtype.ext
      apply stdSimplex.objEquiv.injective
      ext i
      fin_cases i <;> rfl
    rw [he, ← SSet.yonedaEquiv_comp, hσ₁, Equiv.apply_symm_apply]
  have key : ∀ i : Fin 2, ∃ v : (Δ[0] : SSet.{0}) ⟶ Λ[2, 2],
      v ≫ Λ[2, 2].ι = stdSimplex.δ i ≫ stdSimplex.δ (Fin.last 2) ∧
        v ≫ σ = boundary.ι i ≫ ∂Δ[1].ι ≫ SSet.yonedaEquiv.symm z := by
    intro i
    fin_cases i
    · refine ⟨stdSimplex.δ (1 : Fin 2) ≫ horn₂₂.ι₁₂, ?_, ?_⟩
      · rw [Category.assoc, horn.ι_ι]
        exact (stdSimplex.δ_comp_δ (n := 0) (i := 0) (j := 1) (by decide)).symm
      · rw [Category.assoc, hσ₁]
        exact (stdSimplex_δ_comp_yonedaEquiv_symm 1 f).trans ((congrArg SSet.yonedaEquiv.symm
          ((JoinFam.δ_one_mk₁ _).trans (JoinFam.δ_zero_mk₁ _).symm)).trans (hb 0).symm)
    · refine ⟨stdSimplex.δ (1 : Fin 2) ≫ horn₂₂.ι₀₂, ?_, ?_⟩
      · rw [Category.assoc, horn.ι_ι]
        exact (stdSimplex.δ_comp_δ (n := 0) (i := 1) (j := 1) le_rfl).symm
      · rw [Category.assoc, hσ₀]
        exact (stdSimplex_δ_comp_yonedaEquiv_symm 1 g).trans ((congrArg SSet.yonedaEquiv.symm
          ((JoinFam.δ_one_mk₁ _).trans (JoinFam.δ_one_mk₁ _).symm)).trans (hb 1).symm)
  have c3 : ∀ (_ : Fin 1) (m : SimplexCategoryᵒᵖ) (s : (∂Δ[1] : SSet.{0}).obj m)
      (t : (Λ[2, Fin.last 2] : SSet.{0}).obj m),
      t.1 = (stdSimplex.δ (Fin.last 2)).app m s.1 →
        σ.app m t = (∂Δ[1].ι ≫ SSet.yonedaEquiv.symm z).app m s := by
    intro _ m s t ht
    obtain ⟨x, hx⟩ := s
    have hx' := hx
    simp only [boundary_eq_iSup, stdSimplex.face_singleton_compl, Subfunctor.iSup_obj,
      Set.mem_iUnion, Subcomplex.mem_ofSimplex_obj_iff, op_unop] at hx'
    obtain ⟨i, y, rfl⟩ := hx'
    obtain ⟨v, hv₁, hv₂⟩ := key i
    have ht' : t = v.app m (stdSimplex.objEquiv.symm y) :=
      Subtype.ext (ht.trans (ConcreteCategory.congr_hom (congr_app hv₁ m) _).symm)
    rw [ht']
    exact ConcreteCategory.congr_hom (congr_app hv₂ m) _
  have c4 : ∂Δ[1].ι ≫ SSet.yonedaEquiv.symm t₀ =
      (∂Δ[1].ι ≫ SSet.yonedaEquiv.symm z) ≫ JoinFam.proj L := by
    apply boundary.hom_ext
    intro i
    refine ((boundary.ι_ι_assoc i _).trans (stdSimplex_δ_comp_yonedaEquiv_symm i t₀)).trans ?_
    refine Eq.trans (congrArg SSet.yonedaEquiv.symm ?_)
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ JoinFam.proj L) (hb i)).trans
        (SSet.yonedaEquiv_symm_comp _ _))).symm
    fin_cases i <;> exact ComposableArrows.ext₀ rfl
  have c5 : ∀ _ : Fin 1, Λ[2, Fin.last 2].ι ≫ SSet.yonedaEquiv.symm t = σ ≫ JoinFam.proj L := by
    intro _
    apply horn₂₂.isPushout.hom_ext
    · rw [← Category.assoc, ← Category.assoc, hσ₀, SSet.yonedaEquiv_symm_comp]
      refine (congrArg (· ≫ SSet.yonedaEquiv.symm t)
        (horn.ι_ι (Fin.last 2) 1 (by decide))).trans ?_
      refine (stdSimplex_δ_comp_yonedaEquiv_symm 1 t).trans (congrArg SSet.yonedaEquiv.symm ?_)
      refine (nerve.δ₁_mk₂_eq _ _).trans ?_
      exact (congrArg ComposableArrows.mk₁ (Category.id_comp _)).trans
        (nerveMap_app_mk₁ (JoinFam.index L) (𝟙 (JoinFam.point b))).symm
    · rw [← Category.assoc, ← Category.assoc, hσ₁, SSet.yonedaEquiv_symm_comp]
      refine (congrArg (· ≫ SSet.yonedaEquiv.symm t)
        (horn.ι_ι (Fin.last 2) 0 (by decide))).trans ?_
      refine (stdSimplex_δ_comp_yonedaEquiv_symm 0 t).trans (congrArg SSet.yonedaEquiv.symm ?_)
      refine (nerve.δ₀_mk₂_eq _ _).trans ?_
      exact (nerveMap_app_mk₁ (JoinFam.index L) (JoinFam.pointHom hab)).symm
  have c6 : ∀ _ : Fin 1, stdSimplex.δ (Fin.last 2) ≫ SSet.yonedaEquiv.symm t =
      SSet.yonedaEquiv.symm t₀ := fun _ =>
    (stdSimplex_δ_comp_yonedaEquiv_symm (Fin.last 2) t).trans
      (congrArg SSet.yonedaEquiv.symm (nerve.δ₂_mk₂_eq _ _))
  obtain ⟨ω, hω₁, hω₂, -⟩ := H 0 (∂Δ[1].ι ≫ SSet.yonedaEquiv.symm z) (fun _ => σ)
    (SSet.yonedaEquiv.symm t₀) (fun _ => SSet.yonedaEquiv.symm t) c1 c2 c3 c4 c5 c6
  obtain ⟨A, B, h, hs⟩ := ComposableArrows.mk₁_surjective (SSet.yonedaEquiv ω)
  obtain rfl : ω = SSet.yonedaEquiv.symm (ComposableArrows.mk₁ h) := by
    rw [← hs, Equiv.symm_apply_apply]
  have hδ : ∀ i : Fin 2, (nerve (JoinFam L)).δ i (ComposableArrows.mk₁ h) =
      (nerve (JoinFam L)).δ i z := fun i => by
    apply SSet.yonedaEquiv.symm.injective
    let s : (nerve (JoinFam L)) _⦋1⦌ := ComposableArrows.mk₁ h
    have e₁ := stdSimplex_δ_comp_yonedaEquiv_symm i s
    have e₂ := boundary.ι_ι_assoc i (SSet.yonedaEquiv.symm s)
    exact e₁.symm.trans (e₂.symm.trans ((congrArg (boundary.ι i ≫ ·) hω₁).trans (hb i)))
  obtain rfl : A = JoinFam.point b :=
    congrArg (fun s : ComposableArrows (JoinFam L) 0 => s.obj 0)
      ((JoinFam.δ_one_mk₁ h).symm.trans ((hδ 1).trans (JoinFam.δ_one_mk₁ _)))
  obtain rfl : B = JoinFam.point a :=
    congrArg (fun s : ComposableArrows (JoinFam L) 0 => s.obj 0)
      ((JoinFam.δ_zero_mk₁ h).symm.trans ((hδ 0).trans (JoinFam.δ_zero_mk₁ _)))
  have h₂ : ComposableArrows.mk₁ ((JoinFam.index L).map h) =
      ComposableArrows.mk₁ (𝟙 (FinPtd.of.{0} 1)) :=
    (nerveMap_app_mk₁ (JoinFam.index L) h).symm.trans
      (SSet.yonedaEquiv.symm.injective ((SSet.yonedaEquiv_symm_comp _ _).symm.trans hω₂))
  have h₃ : h.1 = some :=
    eq_of_heq (congr_arg_heq (fun s : ComposableArrows FinPtd.{0} 1 => s.hom) h₂)
  exact hba (h.2 (0 : Fin 1) (0 : Fin 1) (congrFun h₃ (0 : Fin 1)))

/-- A symmetric monoidal poset as an ∞-operad. For a join-semilattice `L` with a least element,
the nerve of the category of finite families of elements of `L`, over the nerve of pointed
finite sets, is an ∞-operad: its colours are the elements of `L`, and there is an operation
from `(x_1, …, x_n)` to `y` exactly when `x_i ≤ y` for all `i`. -/
theorem isInfinityOperad_joinFam_proj (L : Type) [SemilatticeSup L] [OrderBot L] :
    IsInfinityOperad (JoinFam.proj L) := by
  refine ⟨inferInstanceAs (Quasicategory (nerve (JoinFam L))),
    fun x g _ hg => JoinFam.isCoCartesianFibration_proj.2 x g hg, ?_, ?_⟩
  · intro n x e hx he
    obtain ⟨X, rfl⟩ := ComposableArrows.mk₀_surjective x
    obtain ⟨m, xm⟩ := X
    obtain rfl : m = n :=
      congrArg (fun s : ComposableArrows FinPtd.{0} 0 => (s.obj 0).card) hx
    have key : ∀ i, ∃ (z : L) (f : (⟨m, xm⟩ : JoinFam L) ⟶ JoinFam.point z),
        e i = ComposableArrows.mk₁ f ∧ f.1 = FinPtd.rho.{0} m i ∧ z ≤ xm i := by
      intro i
      obtain ⟨h₁, h₂, h₃⟩ := he i
      obtain ⟨A, B, f, hf⟩ := ComposableArrows.mk₁_surjective (e i)
      rw [hf] at h₁ h₂ h₃
      obtain rfl : A = ⟨m, xm⟩ :=
        congrArg (fun s : ComposableArrows (JoinFam L) 0 => s.obj 0) h₁
      have h₂' : ComposableArrows.mk₁ ((JoinFam.index L).map f) =
          ComposableArrows.mk₁ (FinPtd.rho.{0} m i) :=
        (nerveMap_app_mk₁ (JoinFam.index L) f).symm.trans h₂
      obtain ⟨-, hB, -⟩ := (mk₁_eq_mk₁_iff _ _).1 h₂'
      obtain ⟨z, rfl⟩ := JoinFam.exists_eq_point_of_card_eq_one B (congrArg FinPtd.card hB)
      have hfρ' : f.1 = FinPtd.rho.{0} m i :=
        eq_of_heq (congr_arg_heq (fun s : ComposableArrows FinPtd.{0} 1 => s.hom) h₂')
      exact ⟨z, f, hf, hfρ', JoinFam.le_of_isCoCartesianEdge_rho xm i f hfρ' h₃⟩
    choose z f hef hf hz using key
    obtain rfl : e = fun i => ComposableArrows.mk₁ (f i) := funext hef
    exact isRelativeProduct_nerveMap (JoinFam.index L) f
      (JoinFam.existsUnique_of_rho xm z f hf hz)
  · intro n c hc
    have key : ∀ i, ∃ z : L, c i = ComposableArrows.mk₀ (JoinFam.point z) := fun i => by
      obtain ⟨Y, hY⟩ := ComposableArrows.mk₀_surjective (c i)
      have h := hc i
      rw [hY] at h
      obtain ⟨z, rfl⟩ := JoinFam.exists_eq_point_of_card_eq_one Y
        (congrArg (fun s : ComposableArrows FinPtd.{0} 0 => (s.obj 0).card) h)
      exact ⟨z, hY⟩
    choose z hz using key
    obtain rfl : c = fun i => ComposableArrows.mk₀ (JoinFam.point (z i)) := funext hz
    exact ⟨ComposableArrows.mk₀ ⟨n, z⟩, fun i => ComposableArrows.mk₁ (JoinFam.rhoHom z i), rfl,
      fun i => ⟨JoinFam.δ_one_mk₁ _, JoinFam.δ_zero_mk₁ _, JoinFam.proj_app_mk₁_rhoHom z i,
        JoinFam.isCoCartesianEdge_rhoHom z i⟩⟩

open FoundationalLemmas.InfinityOperad in
/-- Two isomorphic copies of every pointed finite set form an ∞-operad, equivalent to the
commutative one: the object with given colours is unique only up to equivalence. -/
theorem isInfinityOperad_doubledProj : IsInfinityOperad doubledProj := by
  have hco : ∀ {a b : Doubled} (f : a ⟶ b),
      IsCoCartesianEdge doubledProj (ComposableArrows.mk₁ f : (nerve Doubled) _⦋1⦌) := fun f =>
    (isCoCartesianEdge_nerveMap_mk₁_iff (inducedFunctor _) f).2 fun z g w hw =>
      ⟨InducedCategory.homMk w, ⟨rfl, InducedCategory.hom_ext hw⟩,
        fun h hh => InducedCategory.hom_ext hh.1⟩
  refine ⟨inferInstanceAs (Quasicategory (nerve Doubled)), fun x g _ hx => ?_,
    fun n x e hx he => ?_, fun n c hc => ?_⟩
  · obtain ⟨a, rfl⟩ := ComposableArrows.mk₀_surjective x
    obtain ⟨a', b, f, rfl⟩ := ComposableArrows.mk₁_surjective g
    obtain rfl : a' = (inducedFunctor _).obj a :=
      congrArg (fun s : ComposableArrows FinPtd.{0} 0 => s.obj 0) hx
    let b' : Doubled := (b.card, false)
    exact ⟨ComposableArrows.mk₁ (InducedCategory.homMk f : a ⟶ b'), ComposableArrows.ext₀ rfl,
      (nerveMap_app_mk₁ (inducedFunctor _) _).trans rfl, hco _⟩
  · obtain ⟨a, rfl⟩ := ComposableArrows.mk₀_surjective x
    have key : ∀ i, ∃ (b : Doubled) (f : a ⟶ b), e i = ComposableArrows.mk₁ f := fun i => by
      obtain ⟨a', b, f, hf⟩ := ComposableArrows.mk₁_surjective (e i)
      have h₁ := (he i).1
      rw [hf] at h₁
      obtain rfl : a' = a := congrArg (fun s : ComposableArrows Doubled 0 => s.obj 0) h₁
      exact ⟨b, f, hf⟩
    choose b f hef using key
    obtain rfl : e = fun i => ComposableArrows.mk₁ (f i) := funext hef
    exact isRelativeProduct_nerveMap (inducedFunctor _) f fun y β g hg =>
      ⟨InducedCategory.homMk β, ⟨rfl, fun i => InducedCategory.hom_ext (hg i).symm⟩,
        fun h hh => InducedCategory.hom_ext hh.1⟩
  · let x : Doubled := (n, false)
    have hc' : ∀ i, ∃ b : Doubled, (inducedFunctor _).obj b = FinPtd.of 1 ∧
        c i = ComposableArrows.mk₀ b := fun i => by
      obtain ⟨b, hb⟩ := ComposableArrows.mk₀_surjective (c i)
      have h := hc i
      rw [hb] at h
      exact ⟨b, congrArg (fun s : ComposableArrows FinPtd.{0} 0 => s.obj 0) h, hb⟩
    choose b hb hcb using hc'
    refine ⟨ComposableArrows.mk₀ x, fun i => ComposableArrows.mk₁
      (InducedCategory.homMk (FinPtd.rho.{0} n i ≫ eqToHom (hb i).symm) : x ⟶ b i),
      ComposableArrows.ext₀ rfl, fun i => ⟨ComposableArrows.ext₀ rfl,
        Eq.trans (b := (ComposableArrows.mk₀ (b i) : (nerve Doubled) _⦋0⦌))
          (ComposableArrows.ext₀ rfl) (hcb i).symm, ?_, hco _⟩⟩
    refine (nerveMap_app_mk₁ (inducedFunctor _) _).trans ((mk₁_eq_mk₁_iff _ _).2 ⟨rfl, hb i, ?_⟩)
    simp

/-- The ∞-operad with the two colours `False` and `True`, a unary operation from `False` to
`True`, and an operation from a family of colours to a colour exactly when the members of the
family imply it. -/
theorem isInfinityOperad_joinFam_proj_prop : IsInfinityOperad (JoinFam.proj Prop) :=
  isInfinityOperad_joinFam_proj Prop

/-- That the edges of the second condition be coCartesian matters. In the ∞-operad of a
join-semilattice `L` with elements `a < b`, the unary operation from `a` to `b` is an edge over
the map `ρ^1` from `⟨1⟩` to `⟨1⟩` out of a vertex over `⟨1⟩`; it is not invertible, and it does
not exhibit its source as a relative product. -/
theorem isInfinityOperad_joinFam_proj_and_exists_not_isRelativeProduct (L : Type)
    [SemilatticeSup L] [OrderBot L] {a b : L} (hab : a < b) :
    IsInfinityOperad (JoinFam.proj L) ∧
      ∃ (x : (nerve (JoinFam L)) _⦋0⦌) (e : Fin 1 → (nerve (JoinFam L)) _⦋1⦌),
        (JoinFam.proj L).app _ x = NFin.pt 1 ∧
        (∀ i, (nerve (JoinFam L)).δ 1 (e i) = x ∧
          (JoinFam.proj L).app _ (e i) = (NFin.rho 1 i).edge) ∧
        ¬ IsRelativeProduct (JoinFam.proj L) x e :=
  ⟨isInfinityOperad_joinFam_proj L, ComposableArrows.mk₀ (JoinFam.point a),
    fun _ => ComposableArrows.mk₁ (JoinFam.pointHom hab.le), rfl,
    fun i => ⟨JoinFam.δ_one_mk₁ _, (nerveMap_app_mk₁ (JoinFam.index L) _).trans
      (congrArg ComposableArrows.mk₁ (funext fun j : Fin 1 =>
        ((congrArg some (Subsingleton.elim j (0 : Fin 1))).trans
          (if_pos (Subsingleton.elim j i)).symm :
            (some j : Option (Fin 1)) = if j = i then some (0 : Fin 1) else none)))⟩,
    not_isRelativeProduct_pointHom hab.le hab.not_ge⟩

/-! ### Properties of ∞-operads -/

/-- An ∞-operad has an object over `⟨0⟩`: the product of the empty family of colours. -/
theorem exists_over_zero {O : SSet.{u}} {p : O ⟶ NFin.{u}} (hp : IsInfinityOperad p) :
    ∃ x : O _⦋0⦌, p.app _ x = NFin.pt 0 := by
  obtain ⟨x, -, hx, -⟩ := hp.2.2.2 0 Fin.elim0 fun i => i.elim0
  exact ⟨x, hx⟩

/-- The empty simplicial set over `N(Fin_*)` is not an ∞-operad: nothing lies over `⟨0⟩`. -/
theorem not_isInfinityOperad_bot : ¬ IsInfinityOperad (⊥ : NFin.{u}.Subcomplex).ι := fun h => by
  obtain ⟨x, -⟩ := exists_over_zero h
  exact x.2

/-- A single vertex over `⟨1⟩` is not an ∞-operad: nothing lies over `⟨0⟩`. -/
theorem not_isInfinityOperad_const_one :
    ¬ IsInfinityOperad (SSet.const (NFin.pt 1) : (Δ[0] : SSet.{u}) ⟶ NFin.{u}) := fun h => by
  obtain ⟨x, hx⟩ := exists_over_zero h
  exact absurd (NFin.pt_injective hx) (by decide)

/-- The map of an ∞-operad to `N(Fin_*)` is an inner fibration. -/
theorem innerFibration_of_isInfinityOperad {O : SSet.{u}} {p : O ⟶ NFin.{u}}
    (hp : IsInfinityOperad p) : InnerFibration p :=
  haveI := hp.1
  innerFibration_of_quasicategory_nerve (D := FinPtd.{u}) p

/-! ### Maps into products -/

/-- The second condition in degree zero, surjectivity: in an ∞-operad, given coCartesian edges
`e i` from `x` over the maps `ρⁱ`, an edge `β` of `N(Fin_*)` and components `g i` out of `y` to
the targets of the `e i` over composites of `β` with the `ρⁱ`, some edge from `y` to `x` over `β`
has these components. -/
theorem isInfinityOperad_exists_edge_of_components {O : SSet.{u}} {p : O ⟶ NFin.{u}}
    (hp : IsInfinityOperad p)
    {n : ℕ} {x y : O _⦋0⦌} (hx : p.app _ x = NFin.pt n) (e : Fin n → O _⦋1⦌)
    (he : ∀ i, O.δ 1 (e i) = x ∧ p.app _ (e i) = (NFin.rho n i).edge ∧ IsCoCartesianEdge p (e i))
    (β : NFin.{u} _⦋1⦌) (hβ₁ : NFin.δ 1 β = p.app _ y) (hβ₀ : NFin.δ 0 β = p.app _ x)
    (g : Fin n → O _⦋1⦌) (hg₁ : ∀ i, O.δ 1 (g i) = y)
    (hg₀ : ∀ i, O.δ 0 (g i) = O.δ 0 (e i)) (τ : Fin n → NFin.{u} _⦋2⦌)
    (hτ₂ : ∀ i, NFin.δ 2 (τ i) = β) (hτ₀ : ∀ i, NFin.δ 0 (τ i) = (NFin.rho n i).edge)
    (hτ₁ : ∀ i, NFin.δ 1 (τ i) = p.app _ (g i)) :
    ∃ h : O _⦋1⦌, O.δ 1 h = y ∧ O.δ 0 h = x ∧ p.app _ h = β ∧ ∀ i, ∃ T : O _⦋2⦌,
      O.δ 2 T = h ∧ O.δ 0 T = e i ∧ O.δ 1 T = g i ∧ p.app _ T = τ i :=
  FoundationalLemmas.InfinityOperad.exists_edge_of_components (hp.2.2.1 n x e hx he)
    (fun i => (he i).1) β hβ₁ hβ₀ g hg₁ hg₀ τ hτ₂ (fun i => (hτ₀ i).trans (he i).2.1.symm) hτ₁

/-- The second condition in degree zero, injectivity: two edges into `x` over the same edge of
`N(Fin_*)`, with the same components over the same triangles, are homotopic over it. -/
theorem isInfinityOperad_exists_homotopy_of_components {O : SSet.{u}} {p : O ⟶ NFin.{u}}
    (hp : IsInfinityOperad p)
    {n : ℕ} {x : O _⦋0⦌} (hx : p.app _ x = NFin.pt n) (e : Fin n → O _⦋1⦌)
    (he : ∀ i, O.δ 1 (e i) = x ∧ p.app _ (e i) = (NFin.rho n i).edge ∧ IsCoCartesianEdge p (e i))
    (h h' : O _⦋1⦌) (hh : O.δ 0 h = x) (hh' : O.δ 0 h' = x) (hs : O.δ 1 h = O.δ 1 h')
    (hph : p.app _ h = p.app _ h') (t t' : Fin n → O _⦋2⦌)
    (ht₂ : ∀ i, O.δ 2 (t i) = h) (ht₀ : ∀ i, O.δ 0 (t i) = e i)
    (ht'₂ : ∀ i, O.δ 2 (t' i) = h') (ht'₀ : ∀ i, O.δ 0 (t' i) = e i)
    (ht₁ : ∀ i, O.δ 1 (t i) = O.δ 1 (t' i)) (hpt : ∀ i, p.app _ (t i) = p.app _ (t' i)) :
    ∃ W : O _⦋2⦌, O.δ 2 W = h ∧ O.δ 0 W = O.σ 0 x ∧ O.δ 1 W = h' ∧
      p.app _ W = NFin.σ 1 (p.app _ h) :=
  FoundationalLemmas.InfinityOperad.exists_homotopy_of_components (hp.2.2.1 n x e hx he)
    (fun i => (he i).1) h h' hh hh' hs hph t t' ht₂ ht₀ ht'₂ ht'₀ ht₁ hpt

/-- The colours determine the object: in an ∞-operad two objects over `⟨n⟩` with coCartesian
edges over the `ρⁱ` to the same colours are joined by an edge over the identity of `⟨n⟩` that is
compatible with these edges. -/
theorem isInfinityOperad_exists_edge_of_projections {O : SSet.{u}} {p : O ⟶ NFin.{u}}
    (hp : IsInfinityOperad p) {n : ℕ} {x y : O _⦋0⦌} (hx : p.app _ x = NFin.pt n)
    (hy : p.app _ y = NFin.pt n) {e e' : Fin n → O _⦋1⦌}
    (he : ∀ i, O.δ 1 (e i) = x ∧ p.app _ (e i) = (NFin.rho n i).edge ∧ IsCoCartesianEdge p (e i))
    (he' : ∀ i, O.δ 1 (e' i) = y ∧ p.app _ (e' i) = (NFin.rho n i).edge ∧
      IsCoCartesianEdge p (e' i))
    (hc : ∀ i, O.δ 0 (e' i) = O.δ 0 (e i)) :
    ∃ h : O _⦋1⦌, O.δ 1 h = y ∧ O.δ 0 h = x ∧ p.app _ h = NFin.σ 0 (NFin.pt n) ∧
      ∀ i, ∃ T : O _⦋2⦌, O.δ 2 T = h ∧ O.δ 0 T = e i ∧ O.δ 1 T = e' i ∧
        p.app _ T = NFin.σ 0 (NFin.rho n i).edge := by
  obtain ⟨h, hh, -⟩ := FoundationalLemmas.InfinityOperad.exists_edge_of_projections hp hx he hy
    (fun i => ⟨(he' i).1, (he' i).2.1⟩) hc
  exact ⟨h, hh⟩

/-- In the nerve of `Fin_*` two 2-simplices with the same first two edges are equal. -/
theorem eq_of_δ₂_eq_of_δ₀_eq {s t : NFin.{u} _⦋2⦌} (h₂ : NFin.δ 2 s = NFin.δ 2 t)
    (h₀ : NFin.δ 0 s = NFin.δ 0 t) : s = t := by
  obtain ⟨a, b, c, f, g, rfl⟩ := ComposableArrows.mk₂_surjective s
  obtain ⟨a', b', c', f', g', rfl⟩ := ComposableArrows.mk₂_surjective t
  obtain ⟨rfl, rfl, hf⟩ := (mk₁_eq_mk₁_iff _ _).1
    ((nerve.δ₂_mk₂_eq f g).symm.trans (h₂.trans (nerve.δ₂_mk₂_eq f' g')))
  obtain ⟨_, rfl, hg⟩ := (mk₁_eq_mk₁_iff _ _).1
    ((nerve.δ₀_mk₂_eq f g).symm.trans (h₀.trans (nerve.δ₀_mk₂_eq f' g')))
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hf hg
  rw [hf, hg]

/-- Mapping spaces into a family of colours, surjectivity on components, briefly: given
coCartesian edges `e i : x ⟶ c i` over the maps `ρⁱ`, a map `β` of `Fin_*` and edges `g i` from
`y` to the `c i` over the composites of `β` with the `ρⁱ`, an edge from `y` to `x` over `β` has
the `g i` as its composites with the `e i`. -/
theorem isInfinityOperad_exists_compStruct {O : SSet.{u}} {p : O ⟶ NFin.{u}}
    (hp : IsInfinityOperad p) {n : ℕ} {x y : O _⦋0⦌} {c : Fin n → O _⦋0⦌}
    (hx : p.app _ x = NFin.pt n) (e : ∀ i, SSet.Edge x (c i))
    (he : ∀ i, ((e i).map p).edge = (NFin.rho n i).edge ∧ IsCoCartesianEdge p (e i).edge)
    (β : SSet.Edge (p.app _ y) (p.app _ x)) (g : ∀ i, SSet.Edge y (c i))
    (hg : ∀ i, Nonempty (SSet.Edge.CompStruct β ((e i).map p) ((g i).map p))) :
    ∃ h : SSet.Edge y x, h.map p = β ∧ ∀ i, Nonempty (SSet.Edge.CompStruct h (e i) (g i)) := by
  obtain ⟨h, h₁, h₀, hh, hT⟩ := isInfinityOperad_exists_edge_of_components hp hx
    (fun i => (e i).edge) (fun i => ⟨(e i).src_eq, he i⟩) β.edge β.src_eq β.tgt_eq
    (fun i => (g i).edge) (fun i => (g i).src_eq)
    (fun i => (g i).tgt_eq.trans (e i).tgt_eq.symm) (fun i => (hg i).some.simplex)
    (fun i => (hg i).some.d₂) (fun i => (hg i).some.d₀.trans (he i).1) (fun i => (hg i).some.d₁)
  refine ⟨SSet.Edge.mk h h₁ h₀, SSet.Edge.ext hh, fun i => ?_⟩
  obtain ⟨T, hT₂, hT₀, hT₁, -⟩ := hT i
  exact ⟨SSet.Edge.CompStruct.mk T hT₂ hT₀ hT₁⟩

/-- Mapping spaces into a family of colours, injectivity on components, briefly: two edges into
the object over the same map with the same composites with the `e i` are homotopic. -/
theorem isInfinityOperad_nonempty_compStruct_id {O : SSet.{u}} {p : O ⟶ NFin.{u}}
    (hp : IsInfinityOperad p) {n : ℕ} {x y : O _⦋0⦌} {c : Fin n → O _⦋0⦌}
    (hx : p.app _ x = NFin.pt n) (e : ∀ i, SSet.Edge x (c i))
    (he : ∀ i, ((e i).map p).edge = (NFin.rho n i).edge ∧ IsCoCartesianEdge p (e i).edge)
    (h h' : SSet.Edge y x) (hh : h.map p = h'.map p) (g : ∀ i, SSet.Edge y (c i))
    (ht : ∀ i, Nonempty (SSet.Edge.CompStruct h (e i) (g i)))
    (ht' : ∀ i, Nonempty (SSet.Edge.CompStruct h' (e i) (g i))) :
    Nonempty (SSet.Edge.CompStruct h (SSet.Edge.id x) h') := by
  obtain ⟨W, hW₂, hW₀, hW₁, -⟩ := isInfinityOperad_exists_homotopy_of_components hp hx
    (fun i => (e i).edge) (fun i => ⟨(e i).src_eq, he i⟩) h.edge h'.edge h.tgt_eq h'.tgt_eq
    (h.src_eq.trans h'.src_eq.symm) (congrArg SSet.Edge.edge hh) (fun i => (ht i).some.simplex)
    (fun i => (ht' i).some.simplex) (fun i => (ht i).some.d₂) (fun i => (ht i).some.d₀)
    (fun i => (ht' i).some.d₂) (fun i => (ht' i).some.d₀)
    (fun i => (ht i).some.d₁.trans (ht' i).some.d₁.symm)
    (fun i => eq_of_δ₂_eq_of_δ₀_eq
      (((ht i).some.map p).d₂.trans ((congrArg SSet.Edge.edge hh).trans
        ((ht' i).some.map p).d₂.symm))
      (((ht i).some.map p).d₀.trans ((ht' i).some.map p).d₀.symm))
  exact ⟨SSet.Edge.CompStruct.mk W hW₂ hW₀ hW₁⟩

/-- The colours determine the object, briefly. -/
theorem isInfinityOperad_exists_edge_over_id {O : SSet.{u}} {p : O ⟶ NFin.{u}}
    (hp : IsInfinityOperad p) {n : ℕ} {x y : O _⦋0⦌} {c : Fin n → O _⦋0⦌}
    (hx : p.app _ x = NFin.pt n) (hy : p.app _ y = NFin.pt n)
    (e : ∀ i, SSet.Edge x (c i)) (e' : ∀ i, SSet.Edge y (c i))
    (he : ∀ i, ((e i).map p).edge = (NFin.rho n i).edge ∧ IsCoCartesianEdge p (e i).edge)
    (he' : ∀ i, ((e' i).map p).edge = (NFin.rho n i).edge ∧ IsCoCartesianEdge p (e' i).edge) :
    ∃ h : SSet.Edge y x, (h.map p).edge = NFin.σ 0 (NFin.pt n) ∧
      ∀ i, Nonempty (SSet.Edge.CompStruct h (e i) (e' i)) := by
  obtain ⟨h, h₁, h₀, hh, hT⟩ := isInfinityOperad_exists_edge_of_projections hp hx hy
    (e := fun i => (e i).edge) (e' := fun i => (e' i).edge) (fun i => ⟨(e i).src_eq, he i⟩)
    (fun i => ⟨(e' i).src_eq, he' i⟩) (fun i => (e' i).tgt_eq.trans (e i).tgt_eq.symm)
  refine ⟨SSet.Edge.mk h h₁ h₀, hh, fun i => ?_⟩
  obtain ⟨T, hT₂, hT₀, hT₁, -⟩ := hT i
  exact ⟨SSet.Edge.CompStruct.mk T hT₂ hT₀ hT₁⟩

/-- The second condition matters: the maps that are inert or send everything to the base point
form an ∞-category over `N(Fin_*)` with coCartesian lifts of the inert maps in which every family
of colours is realised, and it is not an ∞-operad. -/
theorem not_isInfinityOperad_inertOrNull :
    ¬ IsInfinityOperad (NFin.arrows FoundationalLemmas.InfinityOperad.inertOrNull.{u}).ι :=
  FoundationalLemmas.InfinityOperad.not_isInfinityOperad_inertOrNull

/-- The colours of the third condition matter: the families of truth values with all members equal,
with the join as tensor product, form no ∞-operad, as no object over `⟨2⟩` has the two colours
`false` and `true`, although over each `⟨n⟩` some object has coCartesian edges over all `ρ^i`. -/
theorem not_isInfinityOperad_constantProj :
    ¬ IsInfinityOperad FoundationalLemmas.InfinityOperad.constantProj := fun h => by
  obtain ⟨c, hc, hno⟩ := FoundationalLemmas.InfinityOperad.not_exists_mixed_projections
  exact hno (h.2.2.2 2 c hc)

/-- In the first condition the lifts of all inert maps have to be coCartesian, not only those of
the maps `ρ^i`: the surjections that are inert or start at three points have lifts of all inert
maps, coCartesian over the `ρ^i`, and form no ∞-operad, as the fold `⟨2⟩ → ⟨1⟩` is missing. -/
theorem not_isInfinityOperad_surjectiveFromThree :
    ¬ IsInfinityOperad
      (NFin.arrows FoundationalLemmas.InfinityOperad.surjectiveFromThree.{u}).ι := fun h => by
  obtain ⟨x, g, hg, hx, hno⟩ :=
    FoundationalLemmas.InfinityOperad.exists_inert_without_coCartesian_lift.{u}
  obtain ⟨e, -, he, hc⟩ := h.2.1 x g hg hx
  exact hno e he hc

open FoundationalLemmas.InfinityOperad in
/-- The second condition also concerns the empty family: with a final object adjoined over `⟨0⟩`
the pointed finite sets are not an ∞-operad, as the new object has no edge to `⟨0⟩`, so `⟨0⟩` is
not final over itself. -/
theorem not_isInfinityOperad_extraFinal : ¬ IsInfinityOperad extraFinalProj := fun h => by
  obtain ⟨f, h₁, h₀, -⟩ := isInfinityOperad_exists_edge_of_components h (n := 0)
    (x := (ComposableArrows.mk₀ (WithTerminal.of (FinPtd.of 0)) : extraFinal _⦋0⦌))
    (y := starVertex) (ComposableArrows.ext₀ rfl) Fin.elim0 (fun i => i.elim0)
    (NFin.σ 0 (NFin.pt 0)) (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl)
    Fin.elim0 (fun i => i.elim0) (fun i => i.elim0) Fin.elim0 (fun i => i.elim0)
    (fun i => i.elim0) (fun i => i.elim0)
  exact not_exists_edge_star _ ⟨f, h₁, h₀⟩

open FoundationalLemmas.InfinityOperad in
/-- The lifts into the colours have to come from one arrow into the object of the family: the
surjections with one label in `ℤ/2` shared by all points of the target have coCartesian lifts of
all inert maps and realise every family of colours, and are no ∞-operad, as the family of the
two distinct labels comes from no arrow into `⟨2⟩`. -/
theorem not_isInfinityOperad_sharedLabel : ¬ IsInfinityOperad sharedLabelProj := fun h => by
  obtain ⟨w, -, -, -, hT⟩ := isInfinityOperad_exists_edge_of_components h (n := 2)
    (x := (ComposableArrows.mk₀ ⟨FinPtd.of 2⟩ : sharedLabel _⦋0⦌))
    (y := ComposableArrows.mk₀ ⟨FinPtd.of 2⟩) (ComposableArrows.ext₀ rfl) (sharedRho 2)
    (fun i => ⟨ComposableArrows.ext₀ rfl, (nerveMap_app_mk₁ SharedLabel.forget _).trans rfl,
      isCoCartesianEdge_sharedLabel _⟩)
    (ComposableArrows.mk₁ (𝟙 (FinPtd.of 2)))
    (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl)
    (fun i => ComposableArrows.mk₁ (SharedLabel.indexed i))
    (fun _ => ComposableArrows.ext₀ rfl) (fun _ => ComposableArrows.ext₀ rfl)
    (fun i => ComposableArrows.mk₂ (𝟙 (FinPtd.of 2)) (FinPtd.rho 2 i))
    (fun i => (nerve.δ₂_mk₂_eq _ _).trans rfl) (fun i => (nerve.δ₀_mk₂_eq _ _).trans rfl)
    (fun i => ((nerve.δ₁_mk₂_eq _ _).trans (congrArg ComposableArrows.mk₁
      (Category.id_comp _))).trans
        (nerveMap_app_mk₁ SharedLabel.forget (SharedLabel.indexed i)).symm)
  obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective w
  have key : ∀ i, ∃ (ha : a = ⟨FinPtd.of 2⟩) (hb : b = ⟨FinPtd.of 2⟩),
      (eqToHom ha.symm ≫ f ≫ eqToHom hb) ≫ SharedLabel.rho 2 i = SharedLabel.indexed i := by
    intro i
    obtain ⟨T, h₂, h₀, h₁, -⟩ := hT i
    obtain ⟨x₀, x₁, x₂, u, v, rfl⟩ := ComposableArrows.mk₂_surjective T
    rw [nerve.δ₂_mk₂_eq] at h₂
    rw [nerve.δ₀_mk₂_eq] at h₀
    rw [nerve.δ₁_mk₂_eq] at h₁
    obtain ⟨rfl, rfl, hu⟩ := (mk₁_eq_mk₁_iff _ _).1 h₂
    obtain ⟨rfl, rfl, hv⟩ := (mk₁_eq_mk₁_iff _ _).1 h₀
    obtain ⟨ha, _, huv⟩ := (mk₁_eq_mk₁_iff _ _).1 h₁
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hu hv huv
    subst hu hv
    subst ha
    exact ⟨rfl, rfl, by simpa using huv⟩
  obtain ⟨ha, hb, -⟩ := key 0
  exact not_exists_comp_rho_eq_indexed
    ⟨eqToHom ha.symm ≫ f ≫ eqToHom hb, fun i => (key i).choose_spec.choose_spec⟩

open FoundationalLemmas.InfinityOperad in
/-- The second condition concerns every arity: the maps that are inert or end at a pointed set of
at most two points are no ∞-operad, as the map `⟨0⟩ → ⟨3⟩` is missing. -/
theorem not_isInfinityOperad_inertOrSmallTarget :
    ¬ IsInfinityOperad (NFin.arrows inertOrSmallTarget.{u}).ι := fun h => by
  obtain ⟨f, hf, hf'⟩ := exists_not_inertOrSmallTarget.{u}
  exact hf' (((isInfinityOperad_arrows_iff _ inertOrSmallTarget_id).1 h).2.2.2 f hf)

open FoundationalLemmas.InfinityOperad in
/-- The third condition concerns every arity: the full simplicial subset of `⟨0⟩`, `⟨1⟩` and `⟨2⟩`
is no ∞-operad, as three copies of the colour `⟨1⟩` have no product. -/
theorem not_isInfinityOperad_atMostTwo : ¬ IsInfinityOperad atMostTwo.{u}.ι := fun h => by
  obtain ⟨c, hc, hno⟩ := not_exists_three_atMostTwo.{u}
  obtain ⟨x, -, hx, -⟩ := h.2.2.2 3 (fun _ => c) fun _ => hc
  exact hno x hx

/-! ### All dimensions -/

open FoundationalLemmas.InfinityOperad MonoidalCategory CartesianMonoidalCategory in
/-- The product of `N(Fin_*)` with a space `K(ℤ/2, 4)` is not an ∞-operad: the fibre over `⟨0⟩`
is not contractible, so that its object is not a product of the empty family. The lifting
problems of the two lowest dimensions can all be solved. -/
theorem not_isInfinityOperad_productProj : ¬ IsInfinityOperad productProj := fun h => by
  let x : productTotal _⦋0⦌ := (NFin.pt 0, (0 : cocyclesOn ⦋0⦌))
  let ω₀ : (∂Δ[5] : SSet.{0}) ⟶ productTotal :=
    CartesianMonoidalCategory.lift (SSet.const (NFin.pt 0)) markedSphere
  obtain ⟨ω, hω, -, -⟩ := h.2.2.1 0 x Fin.elim0 rfl (fun i => i.elim0) 4 ω₀ Fin.elim0
    (SSet.const (NFin.pt 0)) Fin.elim0
    (fun v _ => Prod.ext (ComposableArrows.ext₀ rfl) (subsingleton_vertices _ _))
    (fun i => i.elim0) (fun i => i.elim0)
    (by rw [comp_const, lift_fst]) (fun i => i.elim0) (fun i => i.elim0)
  refine markedSphere_not_extends (ω ≫ snd _ _) ?_
  rw [← Category.assoc, hω, lift_snd]

/-! ### The other nerve of pointed finite sets -/

/-- A map `q` to `N(Fin_*)` is an ∞-operad exactly when a map `p` to the nerve `N(Fin∗)` of
the category `CategoryTheory.FinPointed`, isomorphic to `q` over the isomorphism of the two
nerves, is an ∞-operad in the sense of `SSet.IsInfinityOperad`. -/
theorem isInfinityOperad_iff_finPointedNerve {O₁ O₂ : SSet.{u}} {q : O₁ ⟶ NFin.{u}}
    {p : O₂ ⟶ finPointedNerve.{u}} (ψ : O₁ ≅ O₂) (w : ψ.hom ≫ p = q ≫ nfinIso.hom) :
    IsInfinityOperad q ↔ SSet.IsInfinityOperad p :=
  and_congr (quasicategory_iff_innerFibrations ψ w) (and_congr (inert_lift_iff ψ w)
    (and_congr (relative_product_iff ψ w) (segal_exists_iff ψ w)))

/-- The commutative ∞-operads over the two nerves correspond. -/
theorem isInfinityOperad_comm_iff :
    IsInfinityOperad (𝟙 NFin.{u}) ↔ SSet.IsInfinityOperad (𝟙 finPointedNerve.{u}) :=
  isInfinityOperad_iff_finPointedNerve nfinIso
    ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The associative ∞-operad, the nerve of the category of pointed finite sets and maps with
linearly ordered fibres, is an ∞-operad: in it a map does not determine the operation. -/
theorem isInfinityOperad_assProj :
    IsInfinityOperad (SSet.assProj.{0} ≫ nfinIso.inv) :=
  (isInfinityOperad_iff_finPointedNerve (Iso.refl _)
    ((Category.id_comp _).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) nfinIso.inv_hom_id).trans (Category.comp_id _))).symm)).2
    SymmetricMonoidalBasicSanity.isInfinityOperad_assProj

end InfinityCat
