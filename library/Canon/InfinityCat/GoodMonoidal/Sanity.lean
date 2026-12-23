import Canon.InfinityCat.GoodMonoidal
import Canon.InfinityCat.MonoidalTensor.Sanity
import Canon.InfinityCat.DeltaOfSymmetric.Sanity
import Canon.Lemmas.FoundationalLemmas.GoodDelta.OrdinalProduct
import Canon.Lemmas.FoundationalLemmas.GoodDelta.PreservationNotEnough
import Canon.Lemmas.FoundationalLemmas.GoodTypes.InvolNotGood
import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.InfinityCat.CutBaseChange
import Canon.Lemmas.InfinityCat.DiscreteColimit
import Canon.Lemmas.InfinityCat.EmptyColimit
import Canon.Lemmas.InfinityCat.GoodMonoidalIso
import Canon.Lemmas.InfinityCat.JoinFamiliesColimit
import Canon.Lemmas.InfinityCat.JoinFamiliesMonoidal
import Canon.Lemmas.InfinityCat.MeetFamiliesGoodMonoidal
import Canon.Lemmas.InfinityCat.OrdinalDualNat
import Canon.Lemmas.InfinityCat.RightAnodyne
import Canon.Lemmas.InfinityCat.SiftedConnected
import Canon.Models.FoundationalLemmas.GoodTypes.TypesGood
import Mathlib.Algebra.Group.ULift

/-!
# Tests of good monoidal infinity-categories

A good monoidal infinity-category is a monoidal infinity-category, its underlying
infinity-category has the colimits of every small sifted shape, and it has a tensor product
that carries the colimit cocones of such a shape to colimit cocones.

A frame with the meet as tensor product is good: the colimits of its underlying
infinity-category are the least upper bounds, the vertices of a diagram of a sifted shape are
directed, and the meet of two directed least upper bounds is the least upper bound of the
meets. Its tensor product does not preserve the colimits of the shape of two edges out of one
vertex, which is small and connected, unless the frame is a point: the condition on the
shapes cannot be weakened from sifted to connected.

The monoidal infinity-category of a monoid with only identity morphisms is good: a sifted
simplicial set is connected, a diagram of a connected shape in a set of objects without maps
but identities is constant, and the constant cocone on it is a colimit cocone. For the natural
numbers under multiplication the underlying infinity-category does not have the colimit of the
empty diagram, so that the definition cannot ask for the colimits of all small shapes. The
trivial monoidal infinity-category, the identity of `N(Δᵒᵖ)`, is good.

The filters on the natural numbers with the meet as tensor product are a monoidal
infinity-category whose underlying infinity-category has all colimits and which is not good:
the meet with the filter of cofinite sets does not preserve the least upper bound of the
principal filters of the initial segments, a colimit of the shape of the nerve of the natural
numbers, which is small and sifted. The natural numbers with the maximum as tensor product
are not good either: the diagram of that shape sending each number to itself has no colimit.
The inclusion of the empty simplicial subset of `N(Δᵒᵖ)` is not good, because it is not a
monoidal infinity-category.

The small ordinals followed by the natural numbers in reverse order, with the minimum as tensor
product, are good: a small set of small ordinals is bounded among them. The chain of all small
ordinals is sifted, is not small and has no least upper bound there, so that the definition
cannot ask for the colimits of large shapes. The natural numbers followed by the natural numbers in
reverse order, with the minimum, have tensor products that preserve all small sifted colimits
that exist and are not good, as one is missing.

The small types with the cartesian product are good: their tensor products are the product of two
types, which commutes with every small sifted colimit. As the tensor product is determined up to
natural equivalence, it is enough that one tensor product preserves the colimits.

The types with an involution without fixed point, with disjoint union as tensor product, have the
colimits of all small filtered categories and every tensor product preserves them, and they are
not good, as the colimit of a small sifted shape is missing: the shapes cannot be restricted from
sifted to filtered.

The small ordinals with the ordinal product have the small sifted colimits, the suprema, and every
tensor product preserves them in the right variable for each fixed left factor; they are not good,
as the product is not continuous in the left factor: the preservation is in both variables jointly.
With the opposite product the two factors change places.
-/

namespace InfinityCat

namespace GoodMonoidalSanity

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits

open DeltaMonoidalSanity MonoidalTensorSanity MonoidNerve

/-! ### Colimits in simplicial sets without maps but identities -/

/-- A map from a connected simplicial set to a simplicial set whose edges are loops takes the
same value at all vertices. -/
private theorem app_eq_app_of_forall_edge_loop {K U : SSet.{u + 1}} [K.IsConnected]
    (hU' : ∀ e : U _⦋1⦌, U.δ 1 e = U.δ 0 e)
    (d : K ⟶ U) (k k' : K _⦋0⦌) : d.app _ k = d.app _ k' :=
  congrArg (π₀.lift (fun v : K _⦋0⦌ => d.app (op ⦋0⦌) v) fun _ _ e =>
    (e.map d).src_eq.symm.trans ((hU' _).trans (e.map d).tgt_eq))
    (Subsingleton.elim (π₀.mk k) (π₀.mk k'))

/-- In a simplicial set whose maps are determined on vertices and whose edges are loops every
cocone on a diagram of a connected shape is a colimit cocone. -/
private theorem isColimitCocone_of_isConnected {K U : SSet.{u + 1}} [K.IsConnected]
    (hU : ∀ (X : SSet.{u + 1}) (f g : X ⟶ U), (∀ x : X _⦋0⦌, f.app _ x = g.app _ x) → f = g)
    (hU' : ∀ e : U _⦋1⦌, U.δ 1 e = U.δ 0 e) (k₀ : K _⦋0⦌) (c : K ⊗ Δ[1] ⟶ U) (x : U _⦋0⦌)
    (h : ι₁ ≫ c = SSet.const x) : IsColimitCocone c x := by
  first
    | exact InfinityCat.isColimitCocone_of_forall_edge_loop hU hU' k₀ c x h
    | -- `U` is the nerve of its set of vertices with the discrete order
      letI : PartialOrder (U _⦋0⦌) :=
        { le := fun a b => a = b
          le_refl := fun a => Eq.refl a
          le_trans := fun _ _ _ h h' => Eq.trans h h'
          le_antisymm := fun _ _ h _ => h }
      have hm : ∀ (X : SSet.{u + 1}) {a b e : SimplexCategory} (f : a ⟶ b) (g : b ⟶ e)
          (y : X.obj (op e)), X.map f.op (X.map g.op y) = X.map (f ≫ g).op y :=
        fun X _ _ _ f g y => (ConcreteCategory.congr_hom (X.map_comp g.op f.op) y).symm
      have hid : ∀ (X : SSet.{u + 1}) (ψ : (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌) (y : X _⦋0⦌),
          X.map ψ.op y = y := by
        intro X ψ y
        obtain rfl : ψ = 𝟙 _ := Subsingleton.elim _ _
        exact ConcreteCategory.congr_hom (X.map_id _) y
      have hv : ∀ {n : ℕ} (ψ : (⦋0⦌ : SimplexCategory) ⟶ ⦋n⦌) (y : U _⦋n⦌),
          U.map ψ.op y = U.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op y := by
        intro n ψ y
        let m : (⦋1⦌ : SimplexCategory) ⟶ ⦋n⦌ :=
          SimplexCategory.mkOfLe 0 (ψ.toOrderHom 0) (Fin.zero_le _)
        have h0 : SimplexCategory.δ (n := 0) 0 ≫ m = ψ :=
          (SimplexCategory.eq_const_of_zero _).trans (SimplexCategory.eq_const_of_zero ψ).symm
        have h1 : SimplexCategory.δ (n := 0) 1 ≫ m = SimplexCategory.const ⦋0⦌ ⦋n⦌ 0 :=
          SimplexCategory.eq_const_of_zero _
        have e : U.map (SimplexCategory.δ (n := 0) 1).op (U.map m.op y) =
            U.map (SimplexCategory.δ (n := 0) 0).op (U.map m.op y) := hU' (U.map m.op y)
        rw [hm U, hm U, h0, h1] at e
        exact e.symm
      have hn : ∀ {a b : SimplexCategory} (φ : a ⟶ b) (y : U.obj (op b)),
          U.map (SimplexCategory.const ⦋0⦌ a 0).op (U.map φ.op y) =
            U.map (SimplexCategory.const ⦋0⦌ b 0).op y := fun {a b} φ y =>
        (hm U (SimplexCategory.const ⦋0⦌ a 0) φ y).trans
          (hv (n := b.len) (SimplexCategory.const ⦋0⦌ a 0 ≫ φ) y)
      have hs : ∀ {n : ℕ} (s : Fin (n + 1) ⥤ U _⦋0⦌) (i : Fin (n + 1)), s.obj 0 = s.obj i := by
        intro n s i
        have e := leOfHom (s.map (homOfLE (Fin.zero_le i)))
        exact e
      have hg : ∀ {a b : SimplexCategory} (φ : a ⟶ b) (s : Fin (b.len + 1) ⥤ U _⦋0⦌),
          U.map (SimplexCategory.const a ⦋0⦌ 0).op (s.obj (φ.toOrderHom 0)) =
            U.map φ.op (U.map (SimplexCategory.const b ⦋0⦌ 0).op (s.obj 0)) := by
        intro a b φ s
        rw [hm U, ← hs s (φ.toOrderHom 0),
          Subsingleton.elim (φ ≫ SimplexCategory.const b ⦋0⦌ 0) (SimplexCategory.const a ⦋0⦌ 0)]
      have hk : ∀ (b : SimplexCategory) (s : Fin (b.len + 1) ⥤ U _⦋0⦌),
          (CategoryTheory.Functor.const (Fin (b.len + 1))).obj
            (U.map (SimplexCategory.const ⦋0⦌ b 0).op
              (U.map (SimplexCategory.const b ⦋0⦌ 0).op (s.obj 0))) = s := fun b s =>
        CategoryTheory.Functor.ext
          (fun i => ((hm U (SimplexCategory.const ⦋0⦌ b 0) (SimplexCategory.const b ⦋0⦌ 0)
            (s.obj 0)).trans (hid U _ _)).trans (hs s i))
          fun _ _ _ => Subsingleton.elim _ _
      let f : U ⟶ nerve (U _⦋0⦌) :=
        { app := fun Δ => ↾fun y => (CategoryTheory.Functor.const (Fin (Δ.unop.len + 1))).obj
            (U.map (SimplexCategory.const ⦋0⦌ Δ.unop 0).op y)
          naturality := fun _ Δ' φ => ConcreteCategory.hom_ext _ _ fun y =>
            congrArg (fun a : U _⦋0⦌ =>
              (CategoryTheory.Functor.const (Fin (Δ'.unop.len + 1))).obj a) (hn φ.unop y) }
      let g : nerve (U _⦋0⦌) ⟶ U :=
        { app := fun Δ => ↾fun s : Fin (Δ.unop.len + 1) ⥤ U _⦋0⦌ =>
            U.map (SimplexCategory.const Δ.unop ⦋0⦌ 0).op (s.obj 0)
          naturality := fun _ _ φ => ConcreteCategory.hom_ext _ _ fun s => hg φ.unop s }
      have hfg : f ≫ g = 𝟙 U := hU _ _ _ fun y => by
        change U.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
          (U.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y) = y
        rw [hid U, hid U]
      have hgf : g ≫ f = 𝟙 (nerve (U _⦋0⦌)) :=
        SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun s => hk Δ.unop s
      have hK : HasColimitsOfShape K U := by
        refine HasColimitsOfShape.of_iso (⟨g, f, hgf, hfg⟩ : nerve (U _⦋0⦌) ≅ U)
          ((InfinityCat.hasColimitsOfShape_nerve_iff K).2 fun d => ?_)
        have hd : ∀ k : K _⦋0⦌, nerveEquiv (d.app _ k) = nerveEquiv (d.app _ k₀) := by
          intro k
          have e : U.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (nerveEquiv (d.app _ k)) =
              U.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (nerveEquiv (d.app _ k₀)) :=
            app_eq_app_of_forall_edge_loop hU' (d ≫ g) k k₀
          rwa [hid U, hid U] at e
        refine ⟨nerveEquiv (d.app _ k₀), ?_, fun b hb => hb ⟨k₀, rfl⟩⟩
        rintro _ ⟨k, rfl⟩
        exact (hd k).le
      -- a map from the cylinder to `U` is constant on vertices
      have hp : ∀ (t : K ⊗ Δ[1] ⟶ U) (k : K _⦋0⦌) (a b : (Δ[1] : SSet.{u + 1}) _⦋0⦌),
          t.app (op ⦋0⦌) (k, a) = t.app (op ⦋0⦌) (k, b) := by
        intro t k a b
        let z : (K ⊗ Δ[1] : SSet.{u + 1}).obj (op ⦋1⦌) :=
          (K.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op k, stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
        have hz : ∀ a : (Δ[1] : SSet.{u + 1}) _⦋0⦌, t.app (op ⦋0⦌) (k, a) =
            U.map (stdSimplex.objEquiv a).op (t.app (op ⦋1⦌) z) := by
          intro a
          have ha : ((k, a) : K _⦋0⦌ × (Δ[1] : SSet.{u + 1}) _⦋0⦌) =
              (K ⊗ Δ[1] : SSet.{u + 1}).map (stdSimplex.objEquiv a).op z :=
            Prod.ext
              ((hm K (stdSimplex.objEquiv a) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) k).trans
                (hid K _ k)).symm
              (stdSimplex.objEquiv.injective (Category.comp_id (stdSimplex.objEquiv a)).symm)
          exact (congrArg (fun w : (K ⊗ Δ[1] : SSet.{u + 1}) _⦋0⦌ => t.app (op ⦋0⦌) w) ha).trans
            (ConcreteCategory.congr_hom (t.naturality (stdSimplex.objEquiv a).op) z)
        exact (hz a).trans (((hv (n := 1) (stdSimplex.objEquiv a) _).trans
          (hv (n := 1) (stdSimplex.objEquiv b) _).symm).trans (hz b).symm)
      have hcst : ∀ (t : K ⊗ Δ[1] ⟶ U) (v : (K ⊗ Δ[1] : SSet.{u + 1}) _⦋0⦌),
          t.app (op ⦋0⦌) v = (ι₀ ≫ t).app (op ⦋0⦌) k₀ := by
        rintro t ⟨k, a⟩
        exact (hp t k a ((ι₀ ≫ snd K Δ[1]).app (op ⦋0⦌) k)).trans
          (app_eq_app_of_forall_edge_loop hU' (ι₀ ≫ t) k k₀)
      obtain ⟨c', x', hc', hcol⟩ := hK (ι₀ ≫ c)
      have hcc : c' = c := hU _ _ _ fun v => (hcst c' v).trans
        ((congrArg (fun t : K ⟶ U => t.app (op ⦋0⦌) k₀) hc').trans (hcst c v).symm)
      rw [hcc] at hcol
      have hxx : U.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x' =
          U.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x :=
        congrArg (fun t : K ⟶ U => t.app (op ⦋0⦌) k₀) (hcol.1.symm.trans h)
      rw [hid U, hid U] at hxx
      rw [hxx] at hcol
      exact hcol

/-- A simplicial set whose maps are determined on vertices and whose edges are loops has the
colimits of every connected shape: a diagram of such a shape is constant, and the constant
cocone on it is a colimit cocone. -/
private theorem hasColimitsOfShape_of_forall_edge_loop {K U : SSet.{u + 1}} [K.IsConnected]
    (hU : ∀ (X : SSet.{u + 1}) (f g : X ⟶ U), (∀ x : X _⦋0⦌, f.app _ x = g.app _ x) → f = g)
    (hU' : ∀ e : U _⦋1⦌, U.δ 1 e = U.δ 0 e) : HasColimitsOfShape K U := by
  intro d
  obtain ⟨k₀⟩ : Nonempty (K _⦋0⦌) := inferInstance
  refine ⟨fst _ _ ≫ d, d.app _ k₀, ι₀_fst_assoc _ _, ?_⟩
  refine isColimitCocone_of_isConnected hU hU' k₀ _ _ ?_
  rw [ι₁_fst_assoc, ← const_comp]
  exact hU _ _ _ fun k =>
    app_eq_app_of_forall_edge_loop hU' d k ((SSet.const k₀ : K ⟶ K).app _ k)

/-- Every map to a simplicial set whose maps are determined on vertices and whose edges are
loops preserves the colimits of a connected shape. -/
private theorem preservesColimitsOfShape_of_forall_edge_loop {K C U : SSet.{u + 1}}
    [K.IsConnected] (k₀ : K _⦋0⦌)
    (hU : ∀ (X : SSet.{u + 1}) (f g : X ⟶ U), (∀ x : X _⦋0⦌, f.app _ x = g.app _ x) → f = g)
    (hU' : ∀ e : U _⦋1⦌, U.δ 1 e = U.δ 0 e) (T : C ⟶ U) : PreservesColimitsOfShape K T := by
  intro h x hcol
  obtain ⟨hx, -⟩ := hcol
  refine isColimitCocone_of_isConnected hU hU' k₀ _ _ ?_
  rw [← Category.assoc, hx, const_comp]

/-! ### What a good monoidal infinity-category has -/

section General

variable {V : SSet.{u + 1}} {p : V ⟶ NDelta.{u + 1} 1}

/-- A good monoidal infinity-category is a monoidal infinity-category. -/
theorem IsGoodMonoidal.isDeltaMonoidal (h : IsGoodMonoidal p) : IsDeltaMonoidal 1 p :=
  h.1

/-- The underlying infinity-category of a good monoidal infinity-category has the colimits of
every small sifted shape. -/
theorem IsGoodMonoidal.hasColimitsOfShape (h : IsGoodMonoidal p) (K : SSet.{u + 1})
    (hK : ∀ m, Small.{u} (K.obj m)) (hs : IsSifted K) :
    HasColimitsOfShape K (deltaUnderlying 1 p : SSet.{u + 1}) :=
  (h.2 K hK hs).1

/-- A good monoidal infinity-category has a tensor product, and it preserves the colimits of
every small sifted shape. -/
theorem IsGoodMonoidal.exists_preservesColimitsOfShape (h : IsGoodMonoidal p) :
    ∃ T, IsMonoidalProduct p T ∧ ∀ K : SSet.{u + 1}, (∀ m, Small.{u} (K.obj m)) → IsSifted K →
      PreservesColimitsOfShape K T := by
  have := h.1
  obtain ⟨T, hT⟩ := exists_isMonoidalProduct p
  exact ⟨T, hT, fun K hK hs => (h.2 K hK hs).2 T hT⟩

/-- One tensor product that preserves the colimits is enough: any two are naturally
equivalent. -/
theorem isGoodMonoidal_iff_exists_tensor :
    IsGoodMonoidal p ↔ IsDeltaMonoidal 1 p ∧
      (∀ K : SSet.{u + 1}, (∀ m, Small.{u} (K.obj m)) → IsSifted K →
        HasColimitsOfShape K (deltaUnderlying 1 p : SSet.{u + 1})) ∧
      ∃ T, IsMonoidalProduct p T ∧ ∀ K : SSet.{u + 1}, (∀ m, Small.{u} (K.obj m)) → IsSifted K →
        PreservesColimitsOfShape K T :=
  FoundationalLemmas.GoodTypes.isGoodMonoidal_iff_exists_isMonoidalProduct

/-- A tensor product of a good monoidal infinity-category carries a colimit cocone of a small
sifted shape in the product of two copies of the underlying infinity-category to a colimit
cocone, with vertex the tensor product of the two components of the vertex. -/
theorem IsGoodMonoidal.isColimitCocone_comp (h : IsGoodMonoidal p)
    {T : (deltaUnderlying 1 p : SSet.{u + 1}) ⊗ (deltaUnderlying 1 p : SSet.{u + 1}) ⟶
      (deltaUnderlying 1 p : SSet.{u + 1})} (hT : IsMonoidalProduct p T) {K : SSet.{u + 1}}
    (hK : ∀ m, Small.{u} (K.obj m)) (hs : IsSifted K)
    {c : K ⊗ Δ[1] ⟶ (deltaUnderlying 1 p : SSet.{u + 1}) ⊗ (deltaUnderlying 1 p : SSet.{u + 1})}
    {x : ((deltaUnderlying 1 p : SSet.{u + 1}) ⊗ (deltaUnderlying 1 p : SSet.{u + 1})) _⦋0⦌}
    (hc : IsColimitCocone c x) : IsColimitCocone (c ≫ T) (T.app _ x) :=
  (h.2 K hK hs).2 T hT c x hc

/-- A monoidal infinity-category whose underlying infinity-category is a set of objects with
no maps but identities is good: a small sifted shape is connected, every diagram of that shape
is constant, and every cocone under it is a colimit cocone. -/
theorem isGoodMonoidal_of_forall_edge_loop (hp : IsDeltaMonoidal 1 p)
    (hU : ∀ (X : SSet.{u + 1}) (f g : X ⟶ (deltaUnderlying 1 p : SSet.{u + 1})),
      (∀ x : X _⦋0⦌, f.app _ x = g.app _ x) → f = g)
    (hU' : ∀ e : (deltaUnderlying 1 p : SSet.{u + 1}) _⦋1⦌,
      (deltaUnderlying 1 p : SSet.{u + 1}).δ 1 e = (deltaUnderlying 1 p : SSet.{u + 1}).δ 0 e) :
    IsGoodMonoidal p :=
  ⟨hp, fun K _ hs => by
    have := isConnected_of_isSifted hs
    obtain ⟨k₀⟩ := hs.1
    exact ⟨hasColimitsOfShape_of_forall_edge_loop hU hU',
      fun T _ => preservesColimitsOfShape_of_forall_edge_loop k₀ hU hU' T⟩⟩

/-- Being a good monoidal infinity-category is invariant under an isomorphism over
`N(Δᵒᵖ)`. -/
theorem isGoodMonoidal_iff_of_iso_over {W : SSet.{u + 1}} {q : W ⟶ NDelta.{u + 1} 1}
    (e : V ≅ W) (h : e.hom ≫ q = p) : IsGoodMonoidal p ↔ IsGoodMonoidal q :=
  ⟨IsGoodMonoidal.of_iso_over e h, IsGoodMonoidal.of_iso_over e.symm
    (by rw [Iso.symm_hom, ← h, e.inv_hom_id_assoc])⟩

end General

/-! ### Examples -/

section Examples

/-- The monoidal infinity-category of a frame with the meet as tensor product, a pullback of
the symmetric monoidal one along the nerve of the cut functor, is good. The colimit of a
diagram in its underlying infinity-category, the nerve of the frame, is the least upper bound
of the vertices; the vertices of a diagram of a sifted shape are directed; and in a frame the
meet of the least upper bounds of two families that are directed together is the least upper
bound of the meets. -/
theorem isGoodMonoidal_of_isDeltaOfSymmetric_meetFam {L : Type (u + 1)} [Order.Frame L]
    {V : SSet.{u + 1}} {p : V ⟶ NDelta.{u + 1} 1} (h : IsDeltaOfSymmetric (MeetFam.proj L) p) :
    IsGoodMonoidal p := by
  obtain ⟨t, sq⟩ := h
  exact MeetFam.isGoodMonoidal_of_isPullback sq NDelta.cutsTwo_cut
    (isDeltaMonoidal_of_isPullback_cut sq (MeetFam.isSymmetricMonoidal_proj L))

/-- The underlying infinity-category of the monoidal infinity-category of a lattice with the
meet as tensor product is the nerve of the lattice: its objects are the elements, with a map
from one to another exactly when the first is below the second. -/
theorem nonempty_deltaUnderlying_iso_nerve_of_isDeltaOfSymmetric_meetFam {L : Type (u + 1)}
    [SemilatticeInf L] [OrderTop L] {V : SSet.{u + 1}} {p : V ⟶ NDelta.{u + 1} 1}
    (h : IsDeltaOfSymmetric (MeetFam.proj L) p) :
    Nonempty ((deltaUnderlying 1 p : SSet.{u + 1}) ≅ nerve L) := by
  obtain ⟨t, sq⟩ := h
  exact ⟨MeetFam.deltaIso sq (NDelta.cut_corolla 1)⟩

/-- The sets of points of a one-point type, a frame with two elements, with the intersection
as tensor product are a good monoidal infinity-category. -/
theorem isGoodMonoidal_pullback_snd_meetFam_set :
    IsGoodMonoidal (pullback.snd (MeetFam.proj (Set PUnit.{u + 2})) (NDelta.cut.{u + 1} 1)) :=
  isGoodMonoidal_of_isDeltaOfSymmetric_meetFam
    (DeltaOfSymmetricSanity.isDeltaOfSymmetric_pullback_snd _ 1)

/-- The tensor product of the good monoidal infinity-category of a frame with more than one
element does not preserve the colimits of the shape of the horn `Λ[2, 0]`, two edges out of
one vertex: the colimit of the pairs `(⊥, ⊥) ⟶ (⊤, ⊥)` and `(⊥, ⊥) ⟶ (⊥, ⊤)` is `(⊤, ⊤)`,
with tensor product `⊤`, and the tensor products of the three pairs are `⊥`. That shape is
small and connected, so that it is not sifted, and the condition on the shapes cannot be
weakened from sifted to connected. -/
theorem not_preservesColimitsOfShape_horn_of_isDeltaOfSymmetric_meetFam {L : Type (u + 1)}
    [Order.Frame L] (hL : (⊥ : L) ≠ ⊤) {V : SSet.{u + 1}} {p : V ⟶ NDelta.{u + 1} 1}
    (h : IsDeltaOfSymmetric (MeetFam.proj L) p) :
    IsGoodMonoidal p ∧ ¬ IsSifted (Λ[2, 0] : SSet.{u + 1}) ∧
      ∀ T, IsMonoidalProduct p T → ¬ PreservesColimitsOfShape (Λ[2, 0] : SSet.{u + 1}) T := by
  have hg := isGoodMonoidal_of_isDeltaOfSymmetric_meetFam h
  obtain ⟨t, sq⟩ := h
  have hT : ∀ T, IsMonoidalProduct p T →
      ¬ PreservesColimitsOfShape (Λ[2, 0] : SSet.{u + 1}) T :=
    fun _ hT => MeetFam.not_preservesColimitsOfShape_horn hL sq NDelta.cutsTwo_cut hT
  refine ⟨hg, fun hs => ?_, hT⟩
  have := hg.1
  obtain ⟨T, hT'⟩ := exists_isMonoidalProduct p
  have hsmall : ∀ m, Small.{u} ((Λ[2, 0] : SSet.{u + 1}).obj m) := fun m => by
    have : Finite ((Λ[2, 0] : SSet.{u + 1}).obj m) := Subtype.finite
    exact Countable.toSmall _
  exact hT T hT' ((hg.2 _ hsmall hs).2 T hT')

/-- The small ordinals, followed by the natural numbers in reverse order, with the minimum as
tensor product are good: a small set of ordinals has a supremum, a set that meets the reversed
natural numbers has a greatest element, and in a linear order the minimum preserves directed
suprema. The chain of all small ordinals, a sifted shape that is not small, has no colimit:
each of its upper bounds has a smaller one. So only small shapes are asked. -/
theorem isGoodMonoidal_of_isDeltaOfSymmetric_meetFam_ordinal {V : SSet.{u + 1}}
    {p : V ⟶ NDelta.{u + 1} 1}
    (h : IsDeltaOfSymmetric (MeetFam.proj (Ordinal.{u} ⊕ₗ ℕᵒᵈ)) p) :
    IsGoodMonoidal p ∧ ∃ K : SSet.{u + 1}, IsSifted K ∧
      ¬ HasColimitsOfShape K (deltaUnderlying 1 p : SSet.{u + 1}) := by
  obtain ⟨t, sq⟩ := h
  let e := MeetFam.deltaIso sq (NDelta.cut_corolla 1)
  refine ⟨⟨isDeltaMonoidal_of_isPullback_cut sq (MeetFam.isSymmetricMonoidal_proj _),
    fun K hK hs => ⟨HasColimitsOfShape.of_iso e.symm
      ((InfinityCat.hasColimitsOfShape_nerve_iff K).2 fun d => ?_),
      fun T hT => (MeetFam.preservesColimitsOfShape_iff_of_isMonoidalProduct sq
        NDelta.cutsTwo_cut hT K).2 fun d x hx => ?_⟩⟩,
    nerve Ordinal.{u}, isSifted_nerve_of_semilatticeSup _, fun hc => ?_⟩
  · have := hK (op ⦋0⦌)
    exact exists_isLUB_range_ordinal fun k : K _⦋0⦌ => nerveEquiv (d.app _ k)
  · exact FoundationalLemmas.GoodDelta.isLUB_inf_of_directed
      (fun k : K _⦋0⦌ => nerveEquiv (d.app _ k))
      (hs.exists_le_le _ fun e => nerve_le_of_edge d e) hx
  · exact not_hasColimitsOfShape_nerve_ordinal (hc.of_iso e)

/-- The natural numbers followed by the natural numbers in reverse order, with the minimum as
tensor product, are not good although every tensor product preserves the small sifted colimits:
the colimits are asked to exist as well. -/
theorem not_isGoodMonoidal_meetFam_chain {V : SSet.{u + 1}} {p : V ⟶ NDelta.{u + 1} 1}
    (h : IsDeltaOfSymmetric (MeetFam.proj (ULift.{u + 1} ℕ ⊕ₗ ℕᵒᵈ)) p) :
    IsDeltaMonoidal 1 p ∧
      (∀ K : SSet.{u + 1}, (∀ m, Small.{u} (K.obj m)) → IsSifted K →
        ∀ T, IsMonoidalProduct p T → PreservesColimitsOfShape K T) ∧
      ¬ IsGoodMonoidal p :=
  FoundationalLemmas.GoodDelta.preserves_and_not_isGoodMonoidal_chain h

/-- The monoidal infinity-category of a monoid with only identity morphisms is good. -/
theorem isGoodMonoidal_proj (M : Type (u + 1)) [Monoid M] : IsGoodMonoidal (proj M) :=
  isGoodMonoidal_of_forall_edge_loop (isDeltaMonoidal_proj M)
    (fun _ _ _ h => fibreElements_hom_ext_of_app_zero (barFunctor M) h)
    (δ_one_eq_δ_zero_fibre_nerveMap_π (barFunctor M) _)

/-- The underlying infinity-category of the monoidal infinity-category of the natural numbers
under multiplication, which is good, does not have a colimit of the empty diagram: it has two
objects and no initial one. The colimits are asked of sifted shapes only. -/
theorem not_hasColimitsOfShape_empty_proj :
    ¬ HasColimitsOfShape ((SimplicialObject.const (Type (u + 1))).obj PEmpty)
      (deltaUnderlying 1 (proj (ULift.{u + 1} ℕ)) : SSet.{u + 1}) := by
  intro h
  have : IsEmpty (((SimplicialObject.const (Type (u + 1))).obj PEmpty : SSet.{u + 1}) _⦋0⦌) :=
    inferInstanceAs (IsEmpty PEmpty)
  obtain ⟨hu⟩ := (hasColimitsOfShape_fibre_nerveMap_π_iff_of_isEmpty
    (barFunctor (ULift.{u + 1} ℕ)) (op (DeltaN.corolla 1)) _).1 h
  have h01 := congrFun ((hu.uniq (fun _ : Fin 1 => (ULift.up 0 : ULift.{u + 1} ℕ))).trans
    (hu.uniq (fun _ : Fin 1 => (ULift.up 1 : ULift.{u + 1} ℕ))).symm) 0
  exact absurd (congrArg ULift.down h01) (by decide)

/-- The small types with the cartesian product, whose underlying infinity-category is the nerve of
the category of types and is no partial order, are good: the product of two types commutes with
sifted colimits. -/
theorem isGoodMonoidal_types {V : SSet.{1}} {p : V ⟶ NDelta.{1} 1}
    (h : IsDeltaOfSymmetric TypeProd.proj p) : IsGoodMonoidal.{0} p :=
  FoundationalLemmas.GoodTypes.isGoodMonoidal_of_isDeltaOfSymmetric_typeProd h

/-- Some monoidal infinity-category is the one of the types with the product. -/
theorem exists_isGoodMonoidal_types :
    ∃ (V : SSet.{1}) (p : V ⟶ NDelta.{1} 1),
      IsGoodMonoidal.{0} p ∧ IsDeltaOfSymmetric TypeProd.proj p :=
  ⟨_, _, isGoodMonoidal_types (DeltaOfSymmetricSanity.isDeltaOfSymmetric_pullback_snd _ 1),
    DeltaOfSymmetricSanity.isDeltaOfSymmetric_pullback_snd _ 1⟩

/-- The trivial monoidal infinity-category, the identity of `N(Δᵒᵖ)`, whose underlying
infinity-category is a point, is good. -/
theorem isGoodMonoidal_id : IsGoodMonoidal (𝟙 (NDelta.{u + 1} 1)) :=
  isGoodMonoidal_of_forall_edge_loop (isDeltaMonoidal_id (n := 1))
    (fun _ f g _ => hom_ext_ofSimplex_vertex (NDelta.corolla.{u + 1} 1) f g)
    (fun e => Subtype.ext (eq_of_mem_ofSimplex_vertex (NDelta.corolla.{u + 1} 1)
      ((deltaUnderlying 1 (𝟙 (NDelta.{u + 1} 1)) : SSet.{u + 1}).δ 1 e).2
      ((deltaUnderlying 1 (𝟙 (NDelta.{u + 1} 1)) : SSet.{u + 1}).δ 0 e).2))

/-- The types with an involution without fixed point, with disjoint union as tensor product, have
the colimits of all small filtered categories, preserved by every tensor product, and are not
good: the colimits of the small sifted shapes are more than those of the filtered ones. -/
theorem not_isGoodMonoidal_invol {V : SSet.{1}} {p : V ⟶ NDelta.{1} 1}
    (h : IsDeltaOfSymmetric FoundationalLemmas.GoodTypes.InvolFam.proj p) :
    IsDeltaMonoidal 1 p ∧
      (∀ (J : Type 1) [Category.{0} J] [Small.{0} J] [IsFiltered J],
        HasColimitsOfShape (nerve J) (deltaUnderlying 1 p : SSet.{1}) ∧
          ∀ T, IsMonoidalProduct p T → PreservesColimitsOfShape (nerve J) T) ∧
      ¬ IsGoodMonoidal.{0} p :=
  FoundationalLemmas.GoodTypes.filtered_and_not_isGoodMonoidal_of_isDeltaOfSymmetric_invol h

end Examples

/-! ### Monoidal infinity-categories that are not good -/

section NonExamples

/-- The inclusion of the empty simplicial subset of `N(Δᵒᵖ)` is not good: it is not a monoidal
infinity-category. -/
theorem not_isGoodMonoidal_bot : ¬ IsGoodMonoidal (⊥ : (NDelta.{u + 1} 1).Subcomplex).ι :=
  fun h => not_isDeltaMonoidal_bot Nat.one_pos h.1

/-- The monoidal infinity-category of the filters on the natural numbers with the meet as
tensor product, a pullback of the symmetric monoidal one along the nerve of the cut functor,
is a monoidal infinity-category whose underlying infinity-category has the colimits of every
shape and which is not good: its tensor product does not preserve the colimits of the shape
of the nerve of the natural numbers, which is small and sifted. The principal filters of the
initial segments increase to the greatest filter, whose meet with the filter of cofinite sets
is that filter, while the meet of each of them with it is the least filter. -/
theorem not_isGoodMonoidal_of_isDeltaOfSymmetric_meetFam_filter {V : SSet.{u + 1}}
    {p : V ⟶ NDelta.{u + 1} 1}
    (h : IsDeltaOfSymmetric (MeetFam.proj (Filter (ULift.{u + 1} ℕ))) p) :
    IsDeltaMonoidal 1 p ∧
      (∀ K : SSet.{u + 1}, HasColimitsOfShape K (deltaUnderlying 1 p : SSet.{u + 1})) ∧
        ¬ IsGoodMonoidal p := by
  obtain ⟨t, sq⟩ := h
  have hp := isDeltaMonoidal_of_isPullback_cut sq (MeetFam.isSymmetricMonoidal_proj _)
  exact ⟨hp, MeetFam.hasColimitsOfShape_deltaUnderlying sq (NDelta.cut_corolla 1),
    MeetFam.not_isGoodMonoidal_of_isPullback_filter sq NDelta.cutsTwo_cut hp⟩

/-- The monoidal infinity-category of the natural numbers with the maximum as tensor product,
a pullback of the symmetric monoidal one along the nerve of the cut functor, is a monoidal
infinity-category that is not good: its underlying infinity-category, the nerve of the natural
numbers, does not have the colimit of the diagram of the shape of the nerve of the natural
numbers, which is small and sifted, that sends each number to itself. -/
theorem not_isGoodMonoidal_of_isDeltaOfSymmetric_joinFam_nat {V : SSet.{u + 1}}
    {p : V ⟶ NDelta.{u + 1} 1} (h : IsDeltaOfSymmetric (JoinFam.proj (ULift.{u + 1} ℕ)) p) :
    IsDeltaMonoidal 1 p ∧ ¬ IsGoodMonoidal p := by
  obtain ⟨t, sq⟩ := h
  refine ⟨isDeltaMonoidal_of_isPullback_cut sq (JoinFam.isSymmetricMonoidal_proj _), fun hg => ?_⟩
  obtain ⟨e, -⟩ := exists_deltaUnderlying_iso_of_isPullback_cut sq
  refine JoinFam.not_hasColimitsOfShape_nerve (L := ULift.{u + 1} ℕ)
    (fun y => ⟨⟨y.down + 1⟩, fun hle =>
      absurd (show y.down + 1 ≤ y.down from hle) (by omega)⟩) ?_
  exact ((hg.2 _ small_nerve_nat_obj (isSifted_nerve_of_semilatticeSup _)).1).of_iso e

/-- The ordinals with the product: small sifted colimits exist and are preserved by the tensor
product with a fixed left factor, and they are not good, as `(sup n) * 2 ≠ sup (n * 2)`. -/
theorem not_isGoodMonoidal_ordinal :
    IsDeltaMonoidal 1 (MonoidBar.orderedBarProj Ordinal.{u}) ∧
      (∀ K : SSet.{u + 1}, (∀ m, Small.{u} (K.obj m)) → IsSifted K →
        HasColimitsOfShape K (FoundationalLemmas.GoodDelta.orderedUnderlying Ordinal.{u}) ∧
          ∀ T, IsMonoidalProduct (MonoidBar.orderedBarProj Ordinal.{u}) T →
            ∀ x, PreservesColimitsOfShape K (lift (SSet.const x) (𝟙 _) ≫ T)) ∧
      ¬ IsGoodMonoidal (MonoidBar.orderedBarProj Ordinal.{u}) :=
  FoundationalLemmas.GoodDelta.right_variable_and_not_isGoodMonoidal_ordinal

/-- The ordinals with the opposite product: the colimits are preserved by the tensor product with
a fixed right factor, and they are not good. -/
theorem not_isGoodMonoidal_ordinal_op :
    IsDeltaMonoidal 1 (MonoidBar.orderedBarProj (Ordinal.{u})ᵐᵒᵖ) ∧
      (∀ K : SSet.{u + 1}, (∀ m, Small.{u} (K.obj m)) → IsSifted K →
        HasColimitsOfShape K (FoundationalLemmas.GoodDelta.orderedUnderlying (Ordinal.{u})ᵐᵒᵖ) ∧
          ∀ T, IsMonoidalProduct (MonoidBar.orderedBarProj (Ordinal.{u})ᵐᵒᵖ) T →
            ∀ x, PreservesColimitsOfShape K (lift (𝟙 _) (SSet.const x) ≫ T)) ∧
      ¬ IsGoodMonoidal (MonoidBar.orderedBarProj (Ordinal.{u})ᵐᵒᵖ) :=
  FoundationalLemmas.GoodDelta.left_variable_and_not_isGoodMonoidal_ordinal_op

/-- Some monoidal infinity-category is not good. -/
theorem exists_isDeltaMonoidal_not_isGoodMonoidal :
    ∃ (V : SSet.{u + 1}) (p : V ⟶ NDelta.{u + 1} 1), IsDeltaMonoidal 1 p ∧ ¬ IsGoodMonoidal p :=
  ⟨_, _, not_isGoodMonoidal_of_isDeltaOfSymmetric_joinFam_nat
    (DeltaOfSymmetricSanity.isDeltaOfSymmetric_pullback_snd _ 1)⟩

end NonExamples

end GoodMonoidalSanity

end InfinityCat
