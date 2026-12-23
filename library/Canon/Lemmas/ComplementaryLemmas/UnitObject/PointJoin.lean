import Canon.AlgebraicTopology.Quasicategory.Operad.TensK
import Canon.Lemmas.FoundationalLemmas.CoCartesianSlice.EdgeSlices
import Canon.Lemmas.InfinityCat.CoCartesianOfComposite

/-!
# The join of a point with a simplex and with its boundary

The join of simplicial sets is defined by a Kan extension along the ordinal sum.  A simplex `y` of
`L` gives a simplex `cone y` of the join of a point with `L`, with first vertex the point, and a map
out of this join is known from its values on these cones.  For a standard simplex the join is the
standard simplex of the next dimension, and for its boundary it is the horn at the first vertex.

## Main definitions and results

* `ComplementaryLemmas.PointJoin.cone`, `ComplementaryLemmas.PointJoin.hom_ext`: the cones, and maps that agree on
  them.
* `ComplementaryLemmas.PointJoin.coneSimplex`: `Δ[k + 1]` is the join of a point with `Δ[k]`.
* `ComplementaryLemmas.PointJoin.coneHorn`: `Λ[k + 2, 0]` is the join of a point with `∂Δ[k + 1]`.
* `ComplementaryLemmas.PointJoin.coneHorn_joinRight`: the two are compatible with the inclusions.
-/

universe u

open CategoryTheory MonoidalCategory Limits Simplicial Opposite SSet
open AugmentedSimplexCategory (equivAugmentedSimplicialObject inclusion tensorObjOf inl' inr')
open FoundationalLemmas.CoCartesianSlice (aug augMap top toTop map_toTop toTop_map toTop_top)
open MonoidalCategory.ExternalProduct

noncomputable section

namespace ComplementaryLemmas.PointJoin

section Presheaf

variable {P Q P' Q' F : AugmentedSimplexCategoryᵒᵖ ⥤ Type u}

/-- The element of the join of two presheaves on the augmented simplex category that comes from a
pair of their elements. -/
def pair {a b : AugmentedSimplexCategoryᵒᵖ} (x : P.obj a) (y : Q.obj b) :
    (Augmented.presheafJoin.obj (P, Q)).obj (a ⊗ b) :=
  ((tensor _).lanUnit.app ((externalProductBifunctor _ _ _).obj (P, Q))).app (a, b)
    ((x, y) : P.obj a × Q.obj b)

/-- A map of presheaves takes the element of a pair to that of the pair of images. -/
theorem map_pair {φ : P ⟶ P'} {ψ : Q ⟶ Q'} {a b : AugmentedSimplexCategoryᵒᵖ} (x : P.obj a)
    (y : Q.obj b) : (Augmented.presheafJoin.map ((φ, ψ) : (P, Q) ⟶ (P', Q'))).app (a ⊗ b)
      (pair x y) = pair (φ.app a x) (ψ.app b y) :=
  (congrArg (fun t ↦ t (x, y)) (congrArg ConcreteCategory.hom (NatTrans.congr_app
    ((tensor AugmentedSimplexCategoryᵒᵖ).lanUnit.naturality
      ((externalProductBifunctor _ _ _).map ((φ, ψ) : (P, Q) ⟶ (P', Q')))) (a, b)))).symm

/-- Maps out of a join that agree on all pairs are equal. -/
theorem presheaf_hom_ext {f g : Augmented.presheafJoin.obj (P, Q) ⟶ F}
    (h : ∀ a b (x : P.obj a) (y : Q.obj b), f.app _ (pair x y) = g.app _ (pair x y)) : f = g := by
  refine Functor.hom_ext_of_isLeftKanExtension _ ((tensor AugmentedSimplexCategoryᵒᵖ).lanUnit.app
    ((externalProductBifunctor _ _ _).obj (P, Q))) _ _ ?_
  ext ⟨a, b⟩ ⟨x, y⟩
  exact h a b x y

/-- A natural family on pairs gives a map out of the join. -/
theorem exists_presheaf_desc (φ : ∀ a b, P.obj a → Q.obj b → F.obj (a ⊗ b))
    (hφ : ∀ {a a' b b'} (f : a ⟶ a') (g : b ⟶ b') x y,
      φ a' b' (P.map f x) (Q.map g y) = F.map (f ⊗ₘ g) (φ a b x y)) :
    ∃ d : Augmented.presheafJoin.obj (P, Q) ⟶ F, ∀ a b x y, d.app _ (pair x y) = φ a b x y := by
  let α : (externalProductBifunctor _ _ _).obj (P, Q) ⟶ tensor AugmentedSimplexCategoryᵒᵖ ⋙ F :=
    { app := fun c ↦ ↾fun z : P.obj c.1 × Q.obj c.2 ↦ φ c.1 c.2 z.1 z.2
      naturality := fun c c' f ↦ by
        ext ⟨x, y⟩
        exact hφ f.1 f.2 x y }
  let E := (externalProductBifunctor _ _ _).obj (P, Q)
  let J := (tensor AugmentedSimplexCategoryᵒᵖ).lan.obj E
  let η := (tensor AugmentedSimplexCategoryᵒᵖ).lanUnit.app E
  exact ⟨J.descOfIsLeftKanExtension η F α, fun a b x y ↦ congrArg (fun t ↦ t (x, y))
    (congrArg ConcreteCategory.hom (J.descOfIsLeftKanExtension_fac_app η F α (a, b)))⟩

/-- The operators act on the elements of pairs. -/
theorem presheaf_map_pair {a b a' b' : AugmentedSimplexCategoryᵒᵖ} (f : a ⟶ a') (g : b ⟶ b')
    (x : P.obj a) (y : Q.obj b) : (Augmented.presheafJoin.obj (P, Q)).map (f ⊗ₘ g) (pair x y) =
      pair (P.map f x) (Q.map g y) :=
  (NatTrans.naturality_apply ((tensor AugmentedSimplexCategoryᵒᵖ).lanUnit.app
    ((externalProductBifunctor _ _ _).obj (P, Q))) ((f, g) : (a, b) ⟶ (a', b'))
      ((x, y) : P.obj a × Q.obj b)).symm

end Presheaf

open FoundationalLemmas.CoCartesianSlice

variable {L L' X Y : SSet.{u}} {m n : SimplexCategory}

/-- The cone on a simplex of `L`, a simplex of the join of a point with `L`. -/
def cone (y : L.obj (op n)) : (join.obj (Δ[0], L)).obj (op ⦋n.len + 1⦌) :=
  (join.obj (Δ[0], L)).map (sum₀ n).hom.op
    (pair (P := aug Δ[0]) (Q := aug L) (a := op (.of ⦋0⦌)) (b := op (.of n)) (top 0) y)

/-- The operators act on cones through the second factor. -/
theorem map_cone (θ : m ⟶ n) (y : L.obj (op n)) :
    (join.obj (Δ[0], L)).map (extend₀ θ).op (cone y) = cone (L.map θ.op y) := by
  have h := presheaf_map_pair (P := aug Δ[0]) (Q := aug L) (a := op (.of ⦋0⦌)) (b := op (.of n))
    (𝟙 _) (inclusion.map θ).op (top 0) y
  rw [Functor.map_id_apply] at h
  refine Eq.trans ?_ (congrArg ((join.obj (Δ[0], L)).map (sum₀ m).hom.op) h)
  refine (Functor.map_comp_apply (join.obj (Δ[0], L)) _ _ _).symm.trans
    (Eq.trans ?_ (Functor.map_comp_apply (join.obj (Δ[0], L)) _ _ _))
  refine congrArg (fun t ↦ (join.obj (Δ[0], L)).map t _) (Quiver.Hom.unop_inj ?_)
  change extend₀ θ ≫ (sum₀ n).hom = (sum₀ m).hom ≫ joinHom (𝟙 _) θ
  simp [extend₀]

/-- A map of the second factor takes the cone on a simplex to the cone on its image. -/
theorem joinMap_cone (g : L ⟶ L') (y : L.obj (op n)) :
    (joinRight Δ[0] g).app _ (cone y) = cone (g.app _ y) := by
  refine (NatTrans.naturality_apply (joinRight Δ[0] g) _ _).trans (congrArg _ ?_)
  refine (map_pair (φ := augMap (𝟙 Δ[0])) (ψ := augMap g) (a := op (.of ⦋0⦌)) (b := op (.of n))
    (top 0) y).trans ?_
  rfl

/-- A map out of the join of two simplicial sets, on the augmented presheaves. -/
def augHom {K : SSet.{u}} (f : join.obj (K, L) ⟶ X) :
    Augmented.presheafJoin.obj (aug K, aug L) ⟶ aug X where
  app a := match a with
    | ⟨.of n⟩ => f.app (op n)
    | ⟨.star⟩ => ↾fun _ ↦ Types.terminalIso.inv PUnit.unit
  naturality := by
    rintro ⟨a | a⟩ ⟨b | b⟩ g
    · exact f.naturality (WithInitial.down g.unop).op
    · ext
      exact Types.terminalIso.toEquiv.injective (Subsingleton.elim _ _)
    · exact (show PEmpty from g.unop).elim
    · ext
      exact Types.terminalIso.toEquiv.injective (Subsingleton.elim _ _)

/-- Every pair with a simplex of the point comes from a pair with its top simplex. -/
theorem exists_map_pair_top (y₀ : L _⦋0⦌) {a b : AugmentedSimplexCategoryᵒᵖ}
    (x : (aug Δ[0]).obj a) (y : (aug L).obj b) : ∃ (n : SimplexCategory) (y' : L.obj (op n))
      (t : op (.of ⦋0⦌) ⊗ op (.of n) ⟶ a ⊗ b), pair x y =
        (Augmented.presheafJoin.obj (aug Δ[0], aug L)).map t
          (pair (P := aug Δ[0]) (Q := aug L) (a := op (.of ⦋0⦌)) (b := op (.of n)) (top 0) y') := by
  obtain ⟨a⟩ := a
  rcases b with ⟨n | _⟩
  · refine ⟨n, y, (toTop a x).op ⊗ₘ 𝟙 _, ?_⟩
    rw [presheaf_map_pair, map_toTop, Functor.map_id_apply]
  · refine ⟨⦋0⦌, y₀, (toTop a x).op ⊗ₘ (WithInitial.starInitial.to (.of ⦋0⦌)).op, ?_⟩
    refine Eq.trans ?_ (presheaf_map_pair (P := aug Δ[0]) (Q := aug L) (b := op (.of ⦋0⦌))
      (toTop a x).op (WithInitial.starInitial.to (.of ⦋0⦌)).op (top 0) y₀).symm
    rw [map_toTop]
    exact congrArg (pair x) (Types.terminalIso.toEquiv.injective (Subsingleton.elim _ _))

/-- The pair of the top simplex of the point and a simplex, from the cone on the simplex. -/
theorem map_inv_cone (y : L.obj (op n)) :
    (join.obj (Δ[0], L)).map (sum₀ n).inv.op (cone y) =
      pair (P := aug Δ[0]) (Q := aug L) (a := op (.of ⦋0⦌)) (b := op (.of n)) (top 0) y := by
  refine (Functor.map_comp_apply (join.obj (Δ[0], L)) _ _ _).symm.trans ?_
  rw [← op_comp, Iso.inv_hom_id]
  exact Functor.map_id_apply _ _ _

/-- Maps out of the join of a point with a nonempty simplicial set that agree on the cones are
equal. -/
theorem hom_ext (y₀ : L _⦋0⦌) {f g : join.obj (Δ[0], L) ⟶ X}
    (h : ∀ (n : ℕ) (y : L _⦋n⦌), f.app _ (cone y) = g.app _ (cone y)) : f = g := by
  have key : augHom f = augHom g := by
    refine presheaf_hom_ext fun a b x y ↦ ?_
    obtain ⟨n, y', t, ht⟩ := exists_map_pair_top y₀ x y
    rw [ht, NatTrans.naturality_apply, NatTrans.naturality_apply]
    refine congrArg _ ?_
    change f.app (op (tensorObjOf ⦋0⦌ n)) _ = g.app (op (tensorObjOf ⦋0⦌ n)) _
    rw [← map_inv_cone y']
    refine (NatTrans.naturality_apply f _ _).trans
      ((congrArg _ (h n.len y')).trans (NatTrans.naturality_apply g _ _).symm)
  ext ⟨n⟩ z
  exact congrArg (fun φ ↦ φ.app (op (WithInitial.of n)) z) key

/-- Every simplex is the image of the cone on the top simplex under a map out of the join of a
point with a standard simplex. -/
theorem exists_app_cone_eq {k : ℕ} (s : X _⦋k + 1⦌) :
    ∃ f : join.obj (Δ[0], (Δ[k] : SSet.{u})) ⟶ X,
      f.app _ (cone (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋k⦌))) = s := by
  let s' : (aug X).obj (op (.of ⦋0⦌) ⊗ op (.of ⦋k⦌)) := X.map (sum₀ ⦋k⦌).inv.op s
  obtain ⟨d, hd⟩ := exists_presheaf_desc (P := aug Δ[0]) (Q := aug (Δ[k] : SSet.{u})) (F := aug X)
    (fun a b x y ↦ (aug X).map ((toTop a.unop x).op ⊗ₘ (toTop b.unop y).op) s')
    (fun {a a' b b'} f g x y ↦ by
      rw [show toTop a'.unop ((aug Δ[0]).map f x) = f.unop ≫ toTop a.unop x from toTop_map f.unop x,
        show toTop b'.unop ((aug (Δ[k] : SSet.{u})).map g y) = g.unop ≫ toTop b.unop y from
          toTop_map g.unop y, op_comp, op_comp, ← tensorHom_comp_tensorHom]
      exact Functor.map_comp_apply (aug X) _ _ _)
  refine ⟨{ app := fun n ↦ d.app (op (.of n.unop))
            naturality := fun _ _ f ↦ d.naturality (inclusion.map f.unop).op }, ?_⟩
  refine (NatTrans.naturality_apply d (inclusion.map (sum₀ ⦋k⦌).hom).op _).trans ?_
  have h := hd (op (.of ⦋0⦌)) (op (.of ⦋k⦌)) (top 0) (top k)
  rw [toTop_top, toTop_top, op_id, op_id, id_tensorHom_id, Functor.map_id_apply] at h
  refine (congrArg (X.map (sum₀ ⦋k⦌).hom.op) h).trans ?_
  refine (Functor.map_comp_apply X _ _ _).symm.trans ?_
  rw [← op_comp, Iso.hom_inv_id]
  exact Functor.map_id_apply _ _ _

/-- The first vertex of a cone is the point. -/
theorem map_zero_cone (y : L.obj (op n)) (y' : L.obj (op m)) :
    (join.obj (Δ[0], L)).map (SimplexCategory.const ⦋0⦌ ⦋n.len + 1⦌ 0).op (cone y) =
      (join.obj (Δ[0], L)).map (SimplexCategory.const ⦋0⦌ ⦋m.len + 1⦌ 0).op (cone y') := by
  have key : ∀ {k : SimplexCategory} (z : L.obj (op k)),
      (join.obj (Δ[0], L)).map (SimplexCategory.const ⦋0⦌ ⦋k.len + 1⦌ 0).op (cone z) =
        (Augmented.presheafJoin.obj (aug Δ[0], aug L)).map (ρ_ (WithInitial.of ⦋0⦌)).inv.op
          (pair (P := aug Δ[0]) (Q := aug L) (a := op (.of ⦋0⦌)) (b := op .star) (top 0)
            (Types.terminalIso.inv PUnit.unit)) := by
    intro k z
    rw [← inl'_sum₀]
    refine (Functor.map_comp_apply (join.obj (Δ[0], L)) (sum₀ k).inv.op (inl' ⦋0⦌ k).op _).trans ?_
    rw [map_inv_cone]
    refine (Functor.map_comp_apply (Augmented.presheafJoin.obj (aug Δ[0], aug L))
      (𝟙 (op (.of ⦋0⦌)) ⊗ₘ (WithInitial.starInitial.to (.of k)).op)
        (ρ_ (WithInitial.of ⦋0⦌)).inv.op _).trans (congrArg _ ?_)
    refine (presheaf_map_pair (P := aug Δ[0]) (Q := aug L) _ _ _ _).trans ?_
    rw [Functor.map_id_apply]
    exact congrArg _ (Types.terminalIso.toEquiv.injective (Subsingleton.elim _ _))
  rw [key, key]

/-- Two maps out of the join of a point with a standard simplex are equal if they agree on the cone
on the top simplex. -/
theorem simplex_hom_ext {k : ℕ} {f g : join.obj (Δ[0], (Δ[k] : SSet.{u})) ⟶ X}
    (h : f.app _ (cone (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋k⦌))) =
      g.app _ (cone (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋k⦌)))) : f = g := by
  refine hom_ext (SSet.stdSimplex.obj₀Equiv.symm 0) fun n y ↦ ?_
  have hy : y = (Δ[k] : SSet.{u}).map (SSet.stdSimplex.objEquiv y).op
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋k⦌)) :=
    SSet.stdSimplex.objEquiv.injective (Category.comp_id (SSet.stdSimplex.objEquiv y)).symm
  rw [hy, ← map_cone, NatTrans.naturality_apply, NatTrans.naturality_apply, h]

/-- The standard simplex as the join of its first vertex with the opposite face. -/
def coneSimplex (k : ℕ) : Δ[k + 1] ⟶ join.obj (Δ[0], (Δ[k] : SSet.{u})) :=
  yonedaEquiv.symm (cone (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋k⦌)))

instance (k : ℕ) : IsIso (coneSimplex.{u} k) := by
  obtain ⟨f, hf⟩ := exists_app_cone_eq (X := (Δ[k + 1] : SSet.{u}))
    (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋k + 1⦌))
  refine ⟨f, ?_, ?_⟩
  · apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, coneSimplex, Equiv.apply_symm_apply, hf]
    rfl
  · apply simplex_hom_ext
    refine (congrArg ((coneSimplex k).app _) hf).trans ?_
    exact yonedaEquiv.apply_symm_apply _

/-- A face of a cone that keeps the first vertex is the cone on a face. -/
theorem δ_succ_cone {k : ℕ} (j : Fin (k + 2)) (y : L _⦋k + 1⦌) :
    (join.obj (Δ[0], L)).δ j.succ (cone y) = cone (L.δ j y) := by
  refine Eq.trans ?_ (map_cone (SimplexCategory.δ j) y)
  rw [extend₀_δ]
  rfl

/-- The horn at the first vertex maps to the join of the vertex with the boundary of the opposite
face. -/
theorem exists_coneHorn (k : ℕ) :
    ∃ ν : (Λ[k + 2, 0] : SSet.{u}) ⟶ join.obj (Δ[0], (∂Δ[k + 1] : SSet.{u})),
      ∀ j : Fin (k + 2), horn.ι 0 j.succ (Fin.succ_ne_zero j) ≫ ν =
        SSet.yonedaEquiv.symm (cone (yonedaEquiv (boundary.ι j))) := by
  let g : Fin (k + 3) → (join.obj (Δ[0], (∂Δ[k + 1] : SSet.{u}))) _⦋k + 1⦌ :=
    Fin.cases (cone (yonedaEquiv (boundary.ι 0))) fun j ↦ cone (yonedaEquiv (boundary.ι j))
  obtain ⟨ν, hν⟩ := InfinityCat.exists_hornMap 0 g fun a b hab ha hb ↦ by
    obtain ⟨a, rfl⟩ := Fin.exists_succ_eq.2 (fun h ↦ ha (by rw [h]; rfl) : a ≠ 0)
    obtain ⟨b, rfl⟩ := Fin.exists_succ_eq.2 (fun h ↦ by subst h; simp at hab : b ≠ 0)
    change (join.obj _).δ a.succ (cone (yonedaEquiv (boundary.ι b.succ))) =
      (join.obj _).δ b.succ (cone (yonedaEquiv (boundary.ι a.castSucc)))
    cases k with
    | zero =>
      obtain rfl := Fin.fin_one_eq_zero a
      obtain rfl := Fin.fin_one_eq_zero b
      have h : SimplexCategory.δ (1 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 := by
        ext i
        fin_cases i
        rfl
      change (join.obj _).map (SimplexCategory.δ (1 : Fin 2)).op _ =
        (join.obj _).map (SimplexCategory.δ (1 : Fin 2)).op _
      rw [h]
      exact map_zero_cone _ _
    | succ k =>
      rw [δ_succ_cone, δ_succ_cone]
      refine congrArg cone (Subtype.ext ?_)
      exact congrArg SSet.stdSimplex.objEquiv.symm
        (SimplexCategory.δ_comp_δ (Fin.succ_le_succ_iff.1 hab))
  exact ⟨ν, fun j ↦ hν j.succ _⟩

/-- The horn at the first vertex as the join of the vertex with the boundary of the opposite
face. -/
def coneHorn (k : ℕ) : (Λ[k + 2, 0] : SSet.{u}) ⟶ join.obj (Δ[0], (∂Δ[k + 1] : SSet.{u})) :=
  (exists_coneHorn k).choose

/-- The faces of the horn are the cones on the faces of the boundary. -/
theorem ι_coneHorn {k : ℕ} (j : Fin (k + 2)) :
    horn.ι 0 j.succ (Fin.succ_ne_zero j) ≫ coneHorn k =
      SSet.yonedaEquiv.symm (cone (yonedaEquiv (boundary.ι.{u} j))) :=
  (exists_coneHorn k).choose_spec j

/-- The cone on a face of the boundary comes from the horn. -/
theorem cone_face {k : ℕ} (j : Fin (k + 2)) : cone (yonedaEquiv (boundary.ι.{u} j)) =
    (coneHorn k).app _ (yonedaEquiv (horn.ι 0 j.succ (Fin.succ_ne_zero j))) := by
  rw [← yonedaEquiv_comp, ι_coneHorn, Equiv.apply_symm_apply]

/-- The inclusion of the horn is the join of the vertex with the inclusion of the boundary. -/
theorem coneHorn_joinRight (k : ℕ) :
    coneHorn k ≫ joinRight Δ[0] ∂Δ[k + 1].ι = Λ[k + 2, 0].ι ≫ coneSimplex.{u} (k + 1) := by
  refine horn.hom_ext' fun j hj ↦ ?_
  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hj
  rw [← Category.assoc, ι_coneHorn, horn.ι_ι_assoc]
  apply SSet.yonedaEquiv.injective
  rw [yonedaEquiv_comp, Equiv.apply_symm_apply, joinMap_cone, coneSimplex,
    stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply]
  exact (δ_succ_cone j (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋k + 1⦌))).symm

instance (k : ℕ) : Mono (coneHorn.{u} k) :=
  mono_of_mono_fac (coneHorn_joinRight k)

instance (k : ℕ) : Epi (coneHorn.{u} k) := by
  refine ⟨fun {Z} f g hfg ↦ hom_ext
    ((boundary.ι 0).app _ (SSet.stdSimplex.obj₀Equiv.symm 0)) fun n y ↦ ?_⟩
  obtain ⟨j, z, rfl⟩ : ∃ (j : Fin (k + 2)) (z : (Δ[k] : SSet.{u}) _⦋n⦌),
      (boundary.ι j).app _ z = y := by
    obtain ⟨y, hy⟩ := y
    simp only [boundary_eq_iSup, stdSimplex.face_singleton_compl, Subfunctor.iSup_obj,
      Set.mem_iUnion, Subcomplex.mem_ofSimplex_obj_iff] at hy
    obtain ⟨j, z, rfl⟩ := hy
    exact ⟨j, SSet.stdSimplex.objEquiv.symm z, rfl⟩
  have hz : (boundary.ι j).app _ z = (∂Δ[k + 1] : SSet.{u}).map (SSet.stdSimplex.objEquiv z).op
      (yonedaEquiv (boundary.ι j)) := rfl
  have h := congrArg (fun t ↦ t.app _ (yonedaEquiv (horn.ι 0 j.succ (Fin.succ_ne_zero j)))) hfg
  rw [hz, ← map_cone, NatTrans.naturality_apply, NatTrans.naturality_apply, cone_face]
  exact congrArg _ h

instance (k : ℕ) : IsIso (coneHorn.{u} k) :=
  isIso_of_mono_of_epi _

/-- The simplices of the standard simplex that contain the first vertex are cones. -/
theorem coneSimplex_extend₀ {k : ℕ} (θ : m ⟶ ⦋k⦌) :
    (coneSimplex k).app _ (SSet.stdSimplex.objEquiv.symm (extend₀ θ)) =
      cone (SSet.stdSimplex.objEquiv.{u}.symm θ) :=
  (map_cone θ (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋k⦌))).trans
    (congrArg cone (congrArg SSet.stdSimplex.objEquiv.symm (Category.comp_id θ)))

/-- The inclusion of the second summand into the ordinal sum with a first point. -/
theorem inr'_sum₀ (n : SimplexCategory) :
    inr' ⦋0⦌ n ≫ (sum₀ n).inv = SimplexCategory.δ (0 : Fin (n.len + 2)) := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ Fin.ext ?_))
  change ((inr' ⦋0⦌ n).toOrderHom i : ℕ) = ((0 : Fin (n.len + 2)).succAbove i : ℕ)
  rw [AugmentedSimplexCategory.inr'_eval]
  simp
  omega

/-- The vertex of the second factor is the last vertex of the edge. -/
theorem yonedaEquiv_rightConePoint : SSet.yonedaEquiv (rightConePoint.app (Δ[0] : SSet.{u})) =
    (join.obj (Δ[0], Δ[0])).δ 0 (cone (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) := by
  change _ = (join.obj (Δ[0], Δ[0])).map (SimplexCategory.δ (0 : Fin 2)).op _
  rw [← inr'_sum₀]
  refine Eq.trans ?_ (Functor.map_comp_apply (join.obj (Δ[0], Δ[0])) (sum₀ ⦋0⦌).inv.op
    (inr' ⦋0⦌ ⦋0⦌).op _).symm
  rw [map_inv_cone]
  refine Eq.trans ?_ (Functor.map_comp_apply (Augmented.presheafJoin.obj (aug Δ[0], aug Δ[0]))
    ((WithInitial.starInitial.to (.of ⦋0⦌)).op ⊗ₘ 𝟙 (op (.of ⦋0⦌)))
    (λ_ (WithInitial.of ⦋0⦌)).inv.op _).symm
  refine congrArg _ (Eq.trans ?_ (presheaf_map_pair (P := aug Δ[0]) (Q := aug Δ[0]) _ _ _ _).symm)
  exact congrArg₂ (pair (P := aug Δ[0]) (Q := aug Δ[0]))
    (Types.terminalIso.toEquiv.injective (Subsingleton.elim _ _))
    (Functor.map_id_apply (aug Δ[0]) (op (.of ⦋0⦌)) (top 0)).symm

/-- The vertex of the first factor is the first vertex of the edge. -/
theorem yonedaEquiv_rightConeIncl : SSet.yonedaEquiv (rightConeIncl.app (Δ[0] : SSet.{u})) =
    (join.obj (Δ[0], Δ[0])).δ 1 (cone (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) := by
  have h : SimplexCategory.δ (1 : Fin 2) = inl' ⦋0⦌ ⦋0⦌ ≫ (sum₀ ⦋0⦌).inv := by
    rw [inl'_sum₀]
    ext i
    fin_cases i
    rfl
  change _ = (join.obj (Δ[0], Δ[0])).map (SimplexCategory.δ (1 : Fin 2)).op _
  rw [h]
  refine Eq.trans ?_ (Functor.map_comp_apply (join.obj (Δ[0], Δ[0])) (sum₀ ⦋0⦌).inv.op
    (inl' ⦋0⦌ ⦋0⦌).op _).symm
  rw [map_inv_cone]
  refine Eq.trans ?_ (Functor.map_comp_apply (Augmented.presheafJoin.obj (aug Δ[0], aug Δ[0]))
    (𝟙 (op (.of ⦋0⦌)) ⊗ₘ (WithInitial.starInitial.to (.of ⦋0⦌)).op)
    (ρ_ (WithInitial.of ⦋0⦌)).inv.op _).symm
  refine congrArg _ (Eq.trans ?_ (presheaf_map_pair (P := aug Δ[0]) (Q := aug Δ[0]) _ _ _ _).symm)
  exact congrArg₂ (pair (P := aug Δ[0]) (Q := aug Δ[0]))
    (Functor.map_id_apply (aug Δ[0]) (op (.of ⦋0⦌)) (top 0)).symm
    (Types.terminalIso.toEquiv.injective (Subsingleton.elim _ _))

/-- The vertices of the second factor are the last vertices of the cones on them. -/
theorem yonedaEquiv_rightConePoint_joinRight (v : Δ[0] ⟶ L) :
    SSet.yonedaEquiv (rightConePoint.app Δ[0] ≫ joinRight Δ[0] v) =
      (join.obj (Δ[0], L)).δ 0 (cone (SSet.yonedaEquiv v)) := by
  refine (SSet.yonedaEquiv_comp (rightConePoint.app Δ[0]) (joinRight Δ[0] v)).trans ?_
  rw [yonedaEquiv_rightConePoint]
  exact (δ_naturality_apply (joinRight Δ[0] v) 0 _).trans
    (congrArg ((join.obj (Δ[0], L)).δ 0) (joinMap_cone v _))

end ComplementaryLemmas.PointJoin
