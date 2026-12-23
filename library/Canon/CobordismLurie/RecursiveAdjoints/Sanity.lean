import Canon.CobordismLow.DimensionOne.Sanity
import Canon.CobordismLurie.RecursiveAdjoints
import Canon.HigherCat.Duals
import Canon.HigherCat.Duals.Sanity
import Canon.HigherCat.FullyDualizableCategory.Sanity
import Canon.HigherCat.GammaComplete.Sanity
import Canon.HigherCat.Truncation
import Canon.HigherCat.UnderlyingSegal
import Canon.Lemmas.CobordismLow.DimensionOne.FullyDualizable
import Canon.Lemmas.CobordismLurie.HomotopyBicategory.DoubleNerveBicategory
import Canon.Lemmas.CobordismLurie.RecursiveAdjoints.BarExtension
import Canon.Lemmas.CobordismLurie.RecursiveAdjoints.BarWeights
import Canon.Lemmas.CobordismLurie.RecursiveAdjoints.LineBicategory
import Canon.Lemmas.CobordismLurie.RecursiveAdjoints.SuspensionDiscrete
import Canon.Lemmas.CobordismLurie.RecursiveAdjoints.ZeroSquare
import Canon.Lemmas.HigherCat.HomSpaceSegal
import Canon.Lemmas.HigherCat.MonoidNerveComplete
import Canon.Lemmas.HigherCat.OrderedGammaExtComplete

/-!
# The recursive adjoints and duals on examples

The conditions are evaluated outside their range, on symmetric monoidal categories regarded in one
and two directions, on the delooping of an ordered monoid, where the recursion reaches the
2-morphisms, on a suspension, where it needs two different objects, on the double nerves of
monoids of monotone maps, where adjoints are Galois connections, and on graded lines, where the
2-morphisms are not unique and the triangle identities matter, and on the 2-category of the unit
and an object `Z` with `Z ⊗ Z = Z`, where duals need not be inverses.
-/

namespace CobordismLurie

universe u

open CategoryTheory Opposite HigherCat NUpleSimplicialSpace MonoidalCategory
  CartesianMonoidalCategory

section Range

/-- Outside the range `0 < k < n` nothing is asked. -/
theorem admitsAdjointsRec_of_out_of_range : ∀ {n : ℕ} (k : ℕ) (X : NUpleSimplicialSpace.{u} n)
    (hX : IsNFoldSegal X), k = 0 ∨ n ≤ k → AdmitsAdjointsRec k X hX
  | 0, _, _, _, _ => trivial
  | 1, 0, _, _, _ => trivial
  | 1, 1, _, _, _ => trivial
  | _ + 2, 0, _, _, _ => trivial
  | n + 2, 1, _, _, h => absurd h (by omega)
  | 1, k + 2, X, hX, h => fun a b =>
      admitsAdjointsRec_of_out_of_range (k + 1) (X.homSpace a b) (hX.homSpace a b)
        (Or.inr (by omega))
  | n + 2, k + 2, X, hX, h => fun a b =>
      admitsAdjointsRec_of_out_of_range (k + 1) (X.homSpace a b) (hX.homSpace a b)
        (Or.inr (by omega))

end Range

open Simplicial

section FirstIndex

/-- The first entry of the extended index is the given one, the others are `⦋0⦌`. -/
theorem firstIndexFunctor_obj (n : ℕ) (k : Fin 1 → SimplexCategory) (i : Fin n) :
    (firstIndexFunctor n).obj k i = if (i : ℕ) = 0 then k 0 else ⦋0⦌ := by
  unfold firstIndexFunctor
  simp only [Functor.pi'_obj]
  split_ifs <;> rfl

/-- With one direction the first direction is the whole space. -/
theorem firstIndexFunctor_one : firstIndexFunctor 1 = 𝟭 (Fin 1 → SimplexCategory) :=
  Functor.pi_ext _ _ fun i => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl

/-- Reading an n-uple simplicial space in its first direction is truncation to one index. -/
theorem underlyingOne_eq_truncation (m : ℕ) :
    underlyingOne.{u} (1 + m) = truncation 1 m := by
  have h : firstIndexFunctor (1 + m) = appendZeroFunctor 1 m :=
    Functor.pi_ext _ _ fun i => by
      induction i using Fin.addCases with
      | left j =>
        obtain rfl : j = 0 := Subsingleton.elim _ _
        rw [appendZeroFunctor_comp_eval_castAdd, firstIndexFunctor, Functor.pi'_eval,
          if_pos (by simp)]
      | right j =>
        rw [appendZeroFunctor_comp_eval_natAdd, firstIndexFunctor, Functor.pi'_eval,
          if_neg (by simp)]
  unfold underlyingOne truncation
  rw [h]

/-- With identity morphisms added in a second direction, the first direction gives back the
category. -/
theorem comp_extensionFunctor_comp_underlyingOne (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1) :
    (C ⋙ extensionFunctor 1) ⋙ underlyingOne 2 = C := by
  have h : firstIndexFunctor 2 ⋙ initFunctor 1 = 𝟭 (Fin 1 → SimplexCategory) :=
    Functor.pi_ext _ _ fun i => by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      rfl
  change C ⋙ (Functor.whiskeringLeft _ _ _).obj (firstIndexFunctor 2 ⋙ initFunctor 1).op = C
  rw [h]
  rfl

/-- Duals of objects depend on the symmetric monoidal category only. -/
theorem forall_isDualizable_iff_of_eq {C D : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1} (e : C = D)
    (hC : IsSymmetricMonoidal C) (hD : IsSymmetricMonoidal D) :
    (∀ x, CobordismLow.IsDualizable hC x) ↔ ∀ x, CobordismLow.IsDualizable hD x := by
  subst e
  rfl

/-- For a symmetric monoidal `(∞, 1)`-category duals are duals of objects. -/
theorem hasDualsRec_one_iff {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1}
    (hC : IsSymmetricMonoidalComplete C) :
    HasDualsRec C hC ↔ ∀ x, CobordismLow.IsDualizable hC.1 x := by
  have e : C ⋙ underlyingOne 1 = C := by
    unfold underlyingOne
    rw [firstIndexFunctor_one]
    rfl
  exact ⟨fun h => (forall_isDualizable_iff_of_eq e _ hC.1).1 h.1,
    fun h => ⟨(forall_isDualizable_iff_of_eq e _ hC.1).2 h, fun k hk hk' => absurd hk' (by omega)⟩⟩

/-- For a symmetric monoidal `(∞, 1)`-category the two notions of duals agree. -/
theorem hasDualsRec_one_iff_hasDuals {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1}
    (hC : IsSymmetricMonoidalComplete C) : HasDualsRec C hC ↔ HasDuals C :=
  (hasDualsRec_one_iff hC).trans (CobordismLow.DualLink.hasDuals_iff_forall_isDualizable hC.1).symm

end FirstIndex

section Vect

variable (K : Type u) [Field K]

/-- Finite-dimensional vector spaces have duals, although they have automorphisms besides the
identities. -/
theorem hasDualsRec_fdVectGamma :
    HasDualsRec (fdVectGamma K) (GammaCompleteSanity.isSymmetricMonoidalComplete_fdVectGamma K) :=
  (hasDualsRec_one_iff _).2
    ((CobordismLow.DualLink.hasDuals_iff_forall_isDualizable _).1 (hasDuals_fdVectGamma K))

/-- All vector spaces together do not have duals. -/
theorem not_hasDualsRec_vectGamma :
    ¬ HasDualsRec (vectGamma K) (GammaCompleteSanity.isSymmetricMonoidalComplete_vectGamma K) :=
  fun h => CobordismLow.not_isDualizable_vectGamma_object_polynomial K
    ((hasDualsRec_one_iff _).1 h _)

/-- Regarded as a 2-category with identity 2-morphisms, finite-dimensional vector spaces still
have a dual for every object in the homotopy category: duals of objects are read in the first
direction, where they need not be inverses. -/
theorem isDualizable_fdVectGamma_extension
    (x : (((fdVectGamma K ⋙ extensionFunctor 1) ⋙ underlyingOne 2).obj (1 : ℕ)).Obj) :
    CobordismLow.IsDualizable (isSymmetricMonoidal_comp_underlyingOne
      (GammaCompleteSanity.isSymmetricMonoidalComplete_fdVectGamma K).comp_extensionFunctor) x :=
  (forall_isDualizable_iff_of_eq (comp_extensionFunctor_comp_underlyingOne (fdVectGamma K)) _
    (isSymmetricMonoidal_fdVectGamma K)).2
    ((hasDualsRec_one_iff _).1 (hasDualsRec_fdVectGamma K)) x

end Vect

section Ordered

/-- The natural numbers under addition do not have duals. -/
theorem not_hasDualsRec_orderedGamma_nat :
    ¬ HasDualsRec (orderedGamma (Multiplicative ℕ))
      (isSymmetricMonoidalComplete_orderedGamma_partialOrder _) := fun h =>
  one_ne_zero ((CobordismLow.isDualizable_orderedGamma_nat_iff 1).1
    ((hasDualsRec_one_iff _).1 h _))

/-- A partially ordered group has duals as a symmetric monoidal category. -/
theorem hasDualsRec_orderedGamma_of_group (G : Type u) [CommGroup G] [PartialOrder G]
    [MulLeftMono G] : HasDualsRec (orderedGamma G)
      (isSymmetricMonoidalComplete_orderedGamma_partialOrder G) :=
  (hasDualsRec_one_iff _).2 fun x => by
    rw [← orderedGamma.object_element x]
    exact (CobordismLow.isDualizable_orderedGamma_iff _).2 (Group.isUnit _)

/-- In an order regarded with identity 2-morphisms, an object of a space of morphisms is an
inequality between its ends. -/
theorem le_of_homSpace_extension_orderSpace {P : Type u} [Preorder P]
    {a b : (ofSimplicial.obj (orderSpace P)).extension.Obj}
    (f : ((ofSimplicial.obj (orderSpace P)).extension.homSpace a b).Obj) :
    orderNerve.pt (P := P) a ≤ orderNerve.pt (P := P) b := by
  obtain ⟨e, ⟨p⟩, ⟨q⟩⟩ := mapSpace.exists_edges
    ((ofSimplicial.obj (orderSpace P)).extension.zeroSlice) f
  have hp := congrArg (orderNerve.pt (P := P)) (p.src_eq.symm.trans p.tgt_eq)
  have hq := congrArg (orderNerve.pt (P := P)) (q.src_eq.symm.trans q.tgt_eq)
  change (show Fin 2 →o P from e) 0 = orderNerve.pt (P := P) a at hp
  change (show Fin 2 →o P from e) 1 = orderNerve.pt (P := P) b at hq
  rw [← hp, ← hq]
  exact (show Fin 2 →o P from e).monotone (Fin.zero_le 1)

/-- The ends of the arrows of a partial order with only equalities, regarded with identity
2-morphisms, determine them. -/
theorem mono_ends_extension_orderSpace {P : Type u} [Preorder P] (hP : ∀ x y : P, x ≤ y → x = y)
    (K : (Fin 1 → SimplexCategory)ᵒᵖ) :
    Mono ((lift ((ofSimplicial.obj (orderSpace P)).extension.curry.map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      ((ofSimplicial.obj (orderSpace P)).extension.curry.map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app K) := by
  refine (NatTrans.mono_iff_mono_app _).2 fun j => (CategoryTheory.mono_iff_injective _).2 ?_
  intro e e' h
  have h0 := congrArg (fun t => (Prod.fst t)) h
  have h0' := congrArg (fun t => orderNerve.pt (P := P) t) h0
  change (show Fin 2 →o P from e) 0 = (show Fin 2 →o P from e') 0 at h0'
  refine OrderHom.ext (show Fin 2 →o P from e) (show Fin 2 →o P from e') (funext fun i => ?_)
  exact ((hP _ _ ((show Fin 2 →o P from e).monotone (Fin.zero_le i))).symm.trans h0').trans
    (hP _ _ ((show Fin 2 →o P from e').monotone (Fin.zero_le i)))

/-- The spaces of morphisms of a preorder regarded with identity 2-morphisms have an object
over every inequality. -/
theorem nonempty_homSpace_extension_orderSpace {P : Type u} [Preorder P]
    {a b : (ofSimplicial.obj (orderSpace P)).extension.Obj}
    (h : orderNerve.pt (P := P) a ≤ orderNerve.pt (P := P) b) :
    Nonempty ((ofSimplicial.obj (orderSpace P)).extension.homSpace a b).Obj :=
  ⟨mapSpace.point (ofSimplicial.obj (orderSpace P)).extension.zeroSlice
    (orderNerve.edge (orderNerve.pt (P := P) a) (orderNerve.pt (P := P) b) h)
    (orderNerve.pt_injective (P := P) rfl) (orderNerve.pt_injective (P := P) rfl)⟩

end Ordered

section Delooping

variable {M : Type u} [CommMonoid M] [Preorder M] [MulLeftMono M]

/-- The arrows of the delooping are the category that is delooped. -/
noncomputable def deloopingArrowsIso :
    (deloopingSpace (orderedGammaExt M)).curry _⦋1⦌ ≅ (orderedGammaExt M).obj (1 : ℕ) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {K K'} g => by
    simp [deloopingSpace, deloopingSpaceFunctor, NUpleSimplicialSpace.curry, unconsFunctor,
      consFunctor]
    erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
      Category.id_comp, Category.comp_id]

/-- The level `0` of the delooping is a point. -/
theorem subsingleton_deloopingSpace_zero (K : (Fin 2 → SimplexCategory)ᵒᵖ)
    (j : SimplexCategoryᵒᵖ) :
    Subsingleton ((((deloopingSpace (orderedGammaExt M)).curry _⦋0⦌).obj K).obj j) :=
  ⟨fun s t => OrderHom.ext (show Fin (((unop K) 0).len + 1) →o MonoidChain M 0 from s)
    (show Fin (((unop K) 0).len + 1) →o MonoidChain M 0 from t)
    (funext fun _ => MonoidChain.eq_of_eq_zero rfl _ _)⟩

/-- The map from the endomorphisms of the object of the delooping to the category delooped. -/
noncomputable def deloopingHomToObj (a b : (deloopingSpace (orderedGammaExt M)).Obj) :
    (deloopingSpace (orderedGammaExt M)).homSpace a b ⟶ (orderedGammaExt M).obj (1 : ℕ) :=
  hoPullbackFunctor.fst _ _ ≫ deloopingArrowsIso.hom

/-- It is an isomorphism. -/
theorem isIso_deloopingHomToObj (a b : (deloopingSpace (orderedGammaExt M)).Obj) :
    IsIso (deloopingHomToObj a b) :=
  @IsIso.comp_isIso _ _ _ _ _ _ _
    (isIso_fst_homSpace_of_subsingleton _ subsingleton_deloopingSpace_zero a b) inferInstance

/-- For `x ≤ y` with `¬ y ≤ x` two endomorphisms of the object of the delooping have an arrow
in one direction only. -/
theorem exists_nonempty_homSpace_deloopingSpace {x y : M} (hxy : x ≤ y) (hyx : ¬ y ≤ x)
    (o : (deloopingSpace (orderedGammaExt M)).Obj) :
    ∃ f g : ((deloopingSpace (orderedGammaExt M)).homSpace o o).Obj,
      Nonempty (((deloopingSpace (orderedGammaExt M)).homSpace o o).homSpace f g).Obj ∧
        IsEmpty (((deloopingSpace (orderedGammaExt M)).homSpace o o).homSpace g f).Obj := by
  have := isIso_deloopingHomToObj o o
  let ψ := deloopingHomToObj o o
  let c : M → ((orderedGammaExt M).obj (1 : ℕ)).Obj := fun m =>
    orderNerve.vertex (P := MonoidChain M 1) (MonoidChain.ofList [m] 1)
  have hc : ∀ m, objMap ψ (objMap (inv ψ) (c m)) = c m := fun m =>
    congrArg (fun t : (orderedGammaExt M).obj (1 : ℕ) ⟶ (orderedGammaExt M).obj (1 : ℕ) =>
      objMap t (c m)) (IsIso.inv_hom_id ψ)
  have hle : MonoidChain.ofList [x] 1 ≤ MonoidChain.ofList [y] 1 := by
    rw [MonoidChain.le_iff_one, MonoidChain.ofList_one_entry, MonoidChain.ofList_one_entry]
    exact hxy
  obtain ⟨e⟩ := nonempty_homSpace_extension_orderSpace (P := MonoidChain M 1)
    (a := c x) (b := c y) hle
  refine ⟨_, _, ⟨objMap (homSpaceMap (inv ψ) (c x) (c y)) e⟩, ⟨fun f => ?_⟩⟩
  have h := le_of_homSpace_extension_orderSpace (P := MonoidChain M 1)
    (objMap (homSpaceMap ψ (objMap (inv ψ) (c y)) (objMap (inv ψ) (c x))) f)
  rw [hc, hc] at h
  change MonoidChain.ofList [y] 1 ≤ MonoidChain.ofList [x] 1 at h
  rw [MonoidChain.le_iff_one, MonoidChain.ofList_one_entry, MonoidChain.ofList_one_entry] at h
  exact hyx h

end Delooping

section Criteria

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)} (hX : IsNFoldSegal X)

/-- A 1-morphism with no 1-morphism in the opposite direction has no adjoint. -/
theorem not_admitsAdjointsRec_one_of_isEmpty {a b : X.Obj} (hab : Nonempty (X.homSpace a b).Obj)
    (hba : IsEmpty (X.homSpace b a).Obj) : ¬ AdmitsAdjointsRec 1 X hX := fun h => by
  obtain ⟨f⟩ := hab
  obtain ⟨⟨g, -⟩, -⟩ := h (⟨a⟩ : HomotopyBicategory X hX) ⟨b⟩ (HomotopyBicategory.homMk f)
  exact hba.false (HomotopyBicategory.Hom.arrow g)

/-- When every 1-morphism of the homotopy 2-category is invertible up to 2-isomorphism, there are
adjoints for 1-morphisms: an inverse is a left and a right adjoint (Remark 2.3.14). -/
theorem admitsAdjointsRec_one_of_invertible
    (h : ∀ (a b : HomotopyBicategory X hX) (f : a ⟶ b),
      ∃ g : b ⟶ a, Nonempty (𝟙 a ≅ f ≫ g) ∧ Nonempty (g ≫ f ≅ 𝟙 b)) :
    AdmitsAdjointsRec 1 X hX := by
  intro a b f
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := h a b f
  let e := Bicategory.Equivalence.mkOfAdjointifyCounit η ε
  let e' := Bicategory.Equivalence.mkOfAdjointifyCounit ε.symm η.symm
  exact ⟨⟨g, ⟨⟨e'.unit.hom, e'.counit.hom, e'.left_triangle_hom, e'.right_triangle_hom⟩⟩⟩,
    g, ⟨⟨e.unit.hom, e.counit.hom, e.left_triangle_hom, e.right_triangle_hom⟩⟩⟩

/-- When parallel 1-morphisms and parallel 2-morphisms are equal and 1-morphisms can be
reversed, there are adjoints for 1-morphisms. -/
theorem admitsAdjointsRec_one_of_thin
    (hrev : ∀ a b : X.Obj, Nonempty (X.homSpace a b).Obj → Nonempty (X.homSpace b a).Obj)
    (h : ∀ (a b : X.Obj) K j, Subsingleton (((X.homSpace a b).obj K).obj j)) :
    AdmitsAdjointsRec 1 X hX := by
  have h2 : ∀ (a b : X.Obj) (f g : (X.homSpace a b).Obj),
      Subsingleton ((X.homSpace a b).homSpace f g).Obj := fun a b f g =>
    subsingleton_homSpace_obj_of_subsingleton (X.homSpace a b) (h a b) f g _ _
  intro a b f
  have hs : ∀ (c d : HomotopyBicategory X hX), Subsingleton (c ⟶ d) := fun c d =>
    ⟨fun p q => by
      obtain ⟨p⟩ := p; obtain ⟨q⟩ := q
      exact congrArg HomotopyBicategory.homMk ((h c.obj d.obj _ _).elim p q)⟩
  have hs2 : ∀ {c d : HomotopyBicategory X hX} (p q : c ⟶ d), Subsingleton (p ⟶ q) :=
    fun {c d} p q => ⟨fun x y => by
      obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective x
      obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective y
      exact congrArg SSet.π₀.mk ((h2 c.obj d.obj p.obj q.obj).elim x y)⟩
  obtain ⟨g⟩ := hrev _ _ ⟨f.arrow⟩
  exact ⟨⟨HomotopyBicategory.homMk g,
      ⟨{ unit := eqToHom ((hs _ _).elim _ _)
         counit := eqToHom ((hs _ _).elim _ _)
         left_triangle := (hs2 _ _).elim _ _
         right_triangle := (hs2 _ _).elim _ _ }⟩⟩,
    ⟨HomotopyBicategory.homMk g,
      ⟨{ unit := eqToHom ((hs _ _).elim _ _)
         counit := eqToHom ((hs _ _).elim _ _)
         left_triangle := (hs2 _ _).elim _ _
         right_triangle := (hs2 _ _).elim _ _ }⟩⟩⟩

/-- The criterion without adjoints, for 2-fold Segal spaces. -/
theorem not_admitsAdjointsRec_one_of_isEmpty_twoFold {X : NUpleSimplicialSpace.{u} 2}
    (hX : IsNFoldSegal X) {a b : X.Obj} (hab : Nonempty (X.homSpace a b).Obj)
    (hba : IsEmpty (X.homSpace b a).Obj) : ¬ AdmitsAdjointsRec 1 X hX :=
  not_admitsAdjointsRec_one_of_isEmpty hX hab hba

/-- The criterion with adjoints, carried along an isomorphism of 2-uple simplicial spaces. -/
theorem admitsAdjointsRec_one_of_isIso {X Y : NUpleSimplicialSpace.{u} 2} (hX : IsNFoldSegal X)
    (φ : X ⟶ Y) [IsIso φ] (hpaths : ∀ K, HasConstantPaths ((Y.curry _⦋0⦌).obj K))
    (hmono : ∀ K, Mono ((lift (Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app K))
    (hrev : ∀ a b : Y.Obj, Nonempty (Y.homSpace a b).Obj → Nonempty (Y.homSpace b a).Obj) :
    AdmitsAdjointsRec 1 X hX := by
  refine admitsAdjointsRec_one_of_thin hX (fun a b h => ?_) fun a b K j =>
    subsingleton_homSpace_obj X a b K
      (@HasConstantPaths.of_mono _ _ (((curryMap φ).app (op ⦋0⦌)).app K)
        (inferInstanceAs (Mono (φ.app (op ((consFunctor 1).obj (⦋0⦌, K.unop))))))
        (hpaths K))
      (mono_ends_of_isIso φ K (hmono K)) j
  obtain ⟨e⟩ := h
  have hi : ∀ z, objMap (inv φ) (objMap φ z) = z := fun z =>
    congrArg (fun t : X ⟶ X => objMap t z) (IsIso.hom_inv_id φ)
  obtain ⟨e'⟩ := hrev _ _ ⟨objMap (homSpaceMap φ a b) e⟩
  have e'' := objMap (homSpaceMap (inv φ) (objMap φ b) (objMap φ a)) e'
  rw [hi, hi] at e''
  exact ⟨e''⟩

end Criteria

section Examples

variable {M : Type u} [CommMonoid M] [PartialOrder M] [MulLeftMono M]

/-- A partially ordered commutative monoid with only identity 2-morphisms. -/
theorem isSymmetricMonoidalComplete_orderedGammaExt' :
    IsSymmetricMonoidalComplete (orderedGammaExt M) :=
  isSymmetricMonoidalComplete_orderedGammaExt M fun _ _ h h' => le_antisymm h h'

/-- In a partial order regarded as a 2-category an inequality has no adjoint unless it is an
equality. -/
theorem not_admitsAdjointsRec_one_orderedGammaExt {x y : M} (hxy : x ≤ y) (hyx : ¬ y ≤ x) :
    ¬ AdmitsAdjointsRec 1 ((orderedGammaExt M).obj (1 : ℕ))
      (isSymmetricMonoidalComplete_orderedGammaExt'.1.1 _) := by
  let c : M → ((orderedGammaExt M).obj (1 : ℕ)).Obj := fun m =>
    orderNerve.vertex (P := MonoidChain M 1) (MonoidChain.ofList [m] 1)
  have hiff : ∀ p q : M, MonoidChain.ofList [p] 1 ≤ MonoidChain.ofList [q] 1 ↔ p ≤ q :=
    fun p q => by
      rw [MonoidChain.le_iff_one, MonoidChain.ofList_one_entry, MonoidChain.ofList_one_entry]
  exact not_admitsAdjointsRec_one_of_isEmpty (a := c x) (b := c y) _
    (nonempty_homSpace_extension_orderSpace (P := MonoidChain M 1) ((hiff x y).2 hxy))
    ⟨fun f => hyx ((hiff y x).1 (le_of_homSpace_extension_orderSpace (P := MonoidChain M 1) f))⟩

/-- With equalities as the only morphisms there are adjoints for 1-morphisms. -/
theorem admitsAdjointsRec_one_orderedGammaExt_of_eq (hM : ∀ x y : M, x ≤ y → x = y) :
    AdmitsAdjointsRec 1 ((orderedGammaExt M).obj (1 : ℕ))
      (isSymmetricMonoidalComplete_orderedGammaExt'.1.1 _) := by
  have hP : ∀ c d : MonoidChain M 1, c ≤ d → c = d := fun c d h =>
    MonoidChain.ext_one (hM _ _ ((MonoidChain.le_iff_one c d).1 h))
  let X : NUpleSimplicialSpace.{u} (1 + 1) :=
    (ofSimplicial.obj (orderSpace (MonoidChain M 1))).extension
  have h1 : ∀ (a b : X.Obj) K j, Subsingleton (((X.homSpace a b).obj K).obj j) :=
    fun a b K j => subsingleton_homSpace_obj X a b K (hasConstantPaths_discrete _)
      (mono_ends_extension_orderSpace (P := MonoidChain M 1) hP K) j
  refine admitsAdjointsRec_one_of_thin _ (fun a b h => ?_) h1
  obtain ⟨f⟩ := h
  exact nonempty_homSpace_extension_orderSpace (P := MonoidChain M 1)
    (hP _ _ (le_of_homSpace_extension_orderSpace (P := MonoidChain M 1) f)).ge

/-- The delooping of a partially ordered commutative monoid with identity 2-morphisms only is a
3-fold Segal space with one object. -/
theorem isNFoldSegal_deloopingSpace_orderedGammaExt :
    IsNFoldSegal (deloopingSpace (orderedGammaExt M)) :=
  (isNFoldSegal_delooping_obj_one isSymmetricMonoidalComplete_orderedGammaExt'.1
    fun m K => (isSymmetricMonoidalComplete_orderedGammaExt'.2 m).2.1 K.unop).of_iso
      (deloopingObjOneIso _)

/-- The recursion reaches the spaces of morphisms: in the delooping the inequality is a
2-morphism without an adjoint. -/
theorem not_admitsAdjointsRec_two_deloopingSpace {x y : M} (hxy : x ≤ y) (hyx : ¬ y ≤ x) :
    ¬ AdmitsAdjointsRec 2 (deloopingSpace (orderedGammaExt M))
      isNFoldSegal_deloopingSpace_orderedGammaExt := fun h => by
  let o : (deloopingSpace (orderedGammaExt M)).Obj :=
    (OrderHom.const (Fin 1) (MonoidChain.ofList [] 0) : Fin 1 →o MonoidChain M 0)
  obtain ⟨f, g, hfg, hgf⟩ := exists_nonempty_homSpace_deloopingSpace hxy hyx o
  exact not_admitsAdjointsRec_one_of_isEmpty_twoFold _ hfg hgf (h o o)

/-- The recursion asks nothing more: with equalities as the only morphisms the delooping admits
adjoints for 2-morphisms. -/
theorem admitsAdjointsRec_two_deloopingSpace_of_eq (hM : ∀ x y : M, x ≤ y → x = y) :
    AdmitsAdjointsRec 2 (deloopingSpace (orderedGammaExt M))
      isNFoldSegal_deloopingSpace_orderedGammaExt := by
  intro a b
  have := isIso_deloopingHomToObj (M := M) a b
  have hP : ∀ c d : MonoidChain M 1, c ≤ d → c = d := fun c d h =>
    MonoidChain.ext_one (hM _ _ ((MonoidChain.le_iff_one c d).1 h))
  refine admitsAdjointsRec_one_of_isIso _ (deloopingHomToObj a b)
    (fun _ => hasConstantPaths_discrete _)
    (fun K => mono_ends_extension_orderSpace (P := MonoidChain M 1) hP K) fun f g h => ?_
  obtain ⟨e⟩ := h
  exact nonempty_homSpace_extension_orderSpace (P := MonoidChain M 1)
    (hP _ _ (le_of_homSpace_extension_orderSpace (P := MonoidChain M 1) e)).ge

/-- Duals of objects in the first direction are those of the category. -/
theorem forall_isDualizable_orderedGammaExt (hgrp : ∀ x : M, IsUnit x) :
    ∀ x, CobordismLow.IsDualizable
      (isSymmetricMonoidal_comp_underlyingOne
        (isSymmetricMonoidalComplete_orderedGammaExt' (M := M))) x :=
  (forall_isDualizable_iff_of_eq (comp_extensionFunctor_comp_underlyingOne (orderedGamma M)) _
    (isSymmetricMonoidal_orderedGamma M)).2 fun x => by
    rw [← orderedGamma.object_element x]
    exact (CobordismLow.isDualizable_orderedGamma_iff _).2 (hgrp _)

/-- Duals of objects are not enough: the integers in their order, as a symmetric monoidal
2-category, do not have duals. -/
theorem not_hasDualsRec_orderedGammaExt_int :
    (∀ x, CobordismLow.IsDualizable (isSymmetricMonoidal_comp_underlyingOne
        (isSymmetricMonoidalComplete_orderedGammaExt' (M := Multiplicative ℤ))) x) ∧
      ¬ HasDualsRec (orderedGammaExt (Multiplicative ℤ))
        isSymmetricMonoidalComplete_orderedGammaExt' :=
  ⟨forall_isDualizable_orderedGammaExt fun x => Group.isUnit x, fun h =>
    not_admitsAdjointsRec_one_orderedGammaExt
      (x := Multiplicative.ofAdd (0 : ℤ)) (y := Multiplicative.ofAdd 1) (by decide) (by decide)
      (h.2 1 Nat.one_pos (by decide))⟩

/-- A group with equalities as its only morphisms has duals as a symmetric monoidal 2-category. -/
theorem hasDualsRec_orderedGammaExt_of_eq (hM : ∀ x y : M, x ≤ y → x = y)
    (hgrp : ∀ x : M, IsUnit x) :
    HasDualsRec (orderedGammaExt M) isSymmetricMonoidalComplete_orderedGammaExt' :=
  ⟨forall_isDualizable_orderedGammaExt hgrp, fun k hk hk' => by
    obtain rfl : k = 1 := by omega
    exact admitsAdjointsRec_one_orderedGammaExt_of_eq hM⟩

/-- Adjoints of 1-morphisms do not replace duals of objects: a monoid with equalities as its
only morphisms and an element without inverse does not have duals. -/
theorem not_hasDualsRec_discreteOrder_nat :
    AdmitsAdjointsRec 1 ((orderedGammaExt (DiscreteOrder (Multiplicative ℕ))).obj (1 : ℕ))
        (isSymmetricMonoidalComplete_orderedGammaExt'.1.1 _) ∧
      ¬ HasDualsRec (orderedGammaExt (DiscreteOrder (Multiplicative ℕ)))
        isSymmetricMonoidalComplete_orderedGammaExt' := by
  refine ⟨admitsAdjointsRec_one_orderedGammaExt_of_eq fun _ _ h => h, fun h => ?_⟩
  have h' := (forall_isDualizable_iff_of_eq
    (comp_extensionFunctor_comp_underlyingOne (orderedGamma (DiscreteOrder (Multiplicative ℕ)))) _
    (isSymmetricMonoidal_orderedGamma _)).1 h.1
    (orderedGamma.object (show DiscreteOrder (Multiplicative ℕ) from Multiplicative.ofAdd 1))
  have h₀ := (CobordismLow.isDualizable_orderedGamma_iff
    (show DiscreteOrder (Multiplicative ℕ) from Multiplicative.ofAdd 1)).1 h'
  have h'' : IsUnit (Multiplicative.ofAdd (1 : ℕ)) := h₀
  rw [isUnit_iff_eq_one, ofAdd_eq_one] at h''
  exact one_ne_zero h''

end Examples

section OneSided

/-- The double nerve of the unbounded monotone maps of the natural numbers. -/
theorem isNFoldSegal_doubleNerveSpace_unboundedEnd :
    IsNFoldSegal (doubleNerveSpace UnboundedEnd) :=
  (isCompleteNFoldSegal_monoidNerveSet_comp_discrete UnboundedEnd
    (fun _ _ => UnboundedEnd.eq_of_le_of_le) fun _ => UnboundedEnd.eq_one_of_isUnit).1

/-- The same with the order reversed. -/
theorem isNFoldSegal_doubleNerveSpace_unboundedEnd_dual :
    IsNFoldSegal (doubleNerveSpace UnboundedEndᵒᵈ) :=
  (isCompleteNFoldSegal_monoidNerveSet_comp_discrete UnboundedEndᵒᵈ
    (fun _ _ h h' => UnboundedEnd.eq_of_le_of_le h' h) fun _ h =>
      UnboundedEnd.eq_one_of_isUnit h).1

/-- Left adjoints do not suffice: every unbounded monotone map has a left adjoint, and the
successor has no right adjoint. -/
theorem not_admitsAdjointsRec_one_unboundedEnd :
    (∀ (a b : HomotopyBicategory _ isNFoldSegal_doubleNerveSpace_unboundedEnd) (f : a ⟶ b),
        ∃ l : b ⟶ a, Nonempty (Bicategory.Adjunction l f)) ∧
      ¬ AdmitsAdjointsRec 1 _ isNFoldSegal_doubleNerveSpace_unboundedEnd := by
  have hanti : ∀ x y : UnboundedEnd, x ≤ y → y ≤ x → x = y := fun _ _ =>
    UnboundedEnd.eq_of_le_of_le
  refine ⟨fun a b f => ?_, fun h => ?_⟩
  · obtain ⟨y, hy⟩ := UnboundedEnd.exists_left_adjoint
      (nerveElement (HomotopyBicategory.Hom.arrow f))
    obtain ⟨l, rfl⟩ := exists_nerveElement_eq b.obj a.obj y
    exact ⟨HomotopyBicategory.homMk l, (nonempty_adjunction_iff hanti _ f).2 hy⟩
  · let a : HomotopyBicategory _ isNFoldSegal_doubleNerveSpace_unboundedEnd :=
      ⟨(OrderHom.const (Fin 1) (MonoidChain.ofList [] 0) : Fin 1 →o MonoidChain UnboundedEnd 0)⟩
    obtain ⟨f, hf⟩ := exists_nerveElement_eq a.obj a.obj UnboundedEnd.succ
    obtain ⟨-, r, hr⟩ := h a a (HomotopyBicategory.homMk f)
    have h' := (nonempty_adjunction_iff hanti _ r).1 hr
    refine UnboundedEnd.not_exists_right_adjoint_succ
      ⟨nerveElement (HomotopyBicategory.Hom.arrow r), ?_⟩
    rw [← hf]
    exact h'

/-- Right adjoints do not suffice: in the reversed order every map has a right adjoint, and the
successor has no left adjoint. -/
theorem not_admitsAdjointsRec_one_unboundedEnd_dual :
    (∀ (a b : HomotopyBicategory _ isNFoldSegal_doubleNerveSpace_unboundedEnd_dual) (f : a ⟶ b),
        ∃ r : b ⟶ a, Nonempty (Bicategory.Adjunction f r)) ∧
      ¬ AdmitsAdjointsRec 1 _ isNFoldSegal_doubleNerveSpace_unboundedEnd_dual := by
  have hanti : ∀ x y : UnboundedEndᵒᵈ, x ≤ y → y ≤ x → x = y := fun _ _ h h' =>
    UnboundedEnd.eq_of_le_of_le h' h
  refine ⟨fun a b f => ?_, fun h => ?_⟩
  · obtain ⟨y, hy₁, hy₂⟩ := UnboundedEnd.exists_left_adjoint
      (OrderDual.ofDual (nerveElement (HomotopyBicategory.Hom.arrow f)))
    obtain ⟨r, hr⟩ := exists_nerveElement_eq b.obj a.obj (OrderDual.toDual y)
    refine ⟨HomotopyBicategory.homMk r, (nonempty_adjunction_iff hanti f _).2 ?_⟩
    change _ * nerveElement r ≥ _ ∧ _
    exact hr ▸ ⟨hy₂, hy₁⟩
  · let a : HomotopyBicategory _ isNFoldSegal_doubleNerveSpace_unboundedEnd_dual :=
      ⟨(OrderHom.const (Fin 1) (MonoidChain.ofList [] 0) : Fin 1 →o MonoidChain UnboundedEndᵒᵈ 0)⟩
    obtain ⟨f, hf⟩ := exists_nerveElement_eq a.obj a.obj (OrderDual.toDual UnboundedEnd.succ)
    obtain ⟨⟨l, hl⟩, -⟩ := h a a (HomotopyBicategory.homMk f)
    have h' := (nonempty_adjunction_iff hanti l _).1 hl
    refine UnboundedEnd.not_exists_right_adjoint_succ
      ⟨OrderDual.ofDual (nerveElement (HomotopyBicategory.Hom.arrow l)), ?_⟩
    change _ ∧ _ at h'
    rw [show nerveElement (HomotopyBicategory.Hom.arrow (HomotopyBicategory.homMk f)) = _ from hf]
      at h'
    exact ⟨h'.2, h'.1⟩

end OneSided

section NonInvertible

/-- A monotone self-map of the integers that is unbounded above and below. -/
@[ext]
structure IntEnd where
  /-- The map. -/
  toOrderHom : ℤ →o ℤ
  /-- It takes arbitrarily large values. -/
  above : ∀ b, ∃ a, b ≤ toOrderHom a
  /-- It takes arbitrarily small values. -/
  below : ∀ b, ∃ a, toOrderHom a ≤ b

/-- Composition in diagrammatic order. -/
noncomputable instance IntEnd.instMonoid : Monoid IntEnd where
  mul f g := ⟨g.toOrderHom.comp f.toOrderHom,
    fun b => let ⟨a', ha'⟩ := g.above b; let ⟨a, ha⟩ := f.above a'
      ⟨a, ha'.trans (g.toOrderHom.monotone ha)⟩,
    fun b => let ⟨a', ha'⟩ := g.below b; let ⟨a, ha⟩ := f.below a'
      ⟨a, (g.toOrderHom.monotone ha).trans ha'⟩⟩
  one := ⟨OrderHom.id, fun b => ⟨b, le_rfl⟩, fun b => ⟨b, le_rfl⟩⟩
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl

/-- The pointwise order. -/
noncomputable instance IntEnd.instPartialOrder : PartialOrder IntEnd :=
  PartialOrder.lift IntEnd.toOrderHom fun _ _ h => IntEnd.ext h

/-- Composition is monotone in the second map. -/
instance IntEnd.instMulLeftMono : MulLeftMono IntEnd :=
  ⟨fun f _ _ h a => h (f.toOrderHom a)⟩

/-- Composition is monotone in the first map. -/
instance IntEnd.instMulRightMono : MulRightMono IntEnd :=
  ⟨fun f _ _ h a => f.toOrderHom.monotone (h a)⟩

/-- Every unbounded monotone map of the integers has a left adjoint. -/
theorem IntEnd.exists_left_adjoint (x : IntEnd) : ∃ y : IntEnd, 1 ≤ y * x ∧ x * y ≤ 1 := by
  have hb : ∀ b, ∃ z, ∀ a, b ≤ x.toOrderHom a → z ≤ a := fun b => by
    obtain ⟨z, hz⟩ := x.below (b - 1)
    exact ⟨z, fun a ha => (x.toOrderHom.monotone.reflect_lt (show x.toOrderHom z < _ by omega)).le⟩
  choose l hl using fun b => Int.exists_least_of_bdd (hb b) (x.above b)
  have gc : GaloisConnection l x.toOrderHom := fun b a =>
    ⟨fun h => (hl b).1.trans (x.toOrderHom.monotone h), (hl b).2 a⟩
  exact ⟨⟨⟨l, gc.monotone_l⟩, fun b => ⟨x.toOrderHom b + 1, by
      by_contra hlt
      have h := (gc _ _).1 (le_of_not_ge hlt)
      omega⟩, fun b => ⟨x.toOrderHom b, gc.l_u_le b⟩⟩, gc.le_u_l, gc.l_u_le⟩

/-- Every unbounded monotone map of the integers has a right adjoint. -/
theorem IntEnd.exists_right_adjoint (x : IntEnd) : ∃ y : IntEnd, 1 ≤ x * y ∧ y * x ≤ 1 := by
  have hb : ∀ b, ∃ z, ∀ a, x.toOrderHom a ≤ b → a ≤ z := fun b => by
    obtain ⟨z, hz⟩ := x.above (b + 1)
    exact ⟨z, fun a ha => (x.toOrderHom.monotone.reflect_lt (show _ < x.toOrderHom z by omega)).le⟩
  choose r hr using fun b => Int.exists_greatest_of_bdd (hb b) (x.below b)
  have gc : GaloisConnection x.toOrderHom r := fun a b =>
    ⟨(hr b).2 a, fun h => (x.toOrderHom.monotone h).trans (hr b).1⟩
  exact ⟨⟨⟨r, gc.monotone_u⟩, fun b => ⟨x.toOrderHom b, gc.le_u_l b⟩,
    fun b => ⟨x.toOrderHom b - 1, by
      by_contra hlt
      have h := (gc _ _).2 (le_of_not_ge hlt)
      omega⟩⟩, gc.le_u_l, gc.l_u_le⟩

/-- Doubling. -/
def IntEnd.double : IntEnd where
  toOrderHom := ⟨fun a => 2 * a, fun _ _ h => by dsimp only; omega⟩
  above b := ⟨|b|, show b ≤ 2 * |b| by have := le_abs_self b; have := abs_nonneg b; omega⟩
  below b := ⟨-|b|, show 2 * -|b| ≤ b by have := neg_abs_le b; have := abs_nonneg b; omega⟩

/-- The double nerve of the unbounded monotone maps of the integers. -/
theorem isNFoldSegal_doubleNerveSpace_intEnd : IsNFoldSegal (doubleNerveSpace IntEnd) := by
  refine (isNFoldSegal_comp_discrete_iff _).2 ⟨fun i k => ?_, fun i k l => ?_⟩
  · fin_cases i
    · exact monoidColumn.isStrictSegal IntEnd (k 1).len
    · exact orderNerve.isStrictSegal (MonoidChain IntEnd (k 0).len)
  · fin_cases i
    · have hs := monoidNerveSet_subsingleton IntEnd
        ((freezeFunctor (0 : Fin 2) k).obj (zeroIndex 2)) rfl
      have ht := monoidNerveSet_subsingleton IntEnd ((freezeFunctor (0 : Fin 2) k).obj l) rfl
      exact ⟨fun a b _ => hs.elim a b, fun b =>
        ⟨OrderHom.const _ (MonoidChain.ofList [] _), ht.elim _ b⟩⟩
    · exact (Function.bijective_id :
        Function.Bijective (id : (Fin 1 →o MonoidChain IntEnd (k 0).len) → _))

/-- Adjoints need not be inverses: every 1-morphism of the double nerve of the unbounded monotone
maps of the integers has both adjoints, and doubling is not invertible. -/
theorem admitsAdjointsRec_one_intEnd :
    AdmitsAdjointsRec 1 _ isNFoldSegal_doubleNerveSpace_intEnd ∧
      ∃ (a : HomotopyBicategory _ isNFoldSegal_doubleNerveSpace_intEnd) (f : a ⟶ a),
        ¬ ∃ g : a ⟶ a, Nonempty (g ≫ f ≅ 𝟙 a) := by
  have hanti : ∀ x y : IntEnd, x ≤ y → y ≤ x → x = y := fun _ _ => le_antisymm
  refine ⟨fun a b f => ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨y, hy⟩ := IntEnd.exists_left_adjoint
      (nerveElement (HomotopyBicategory.Hom.arrow f))
    obtain ⟨l, rfl⟩ := exists_nerveElement_eq b.obj a.obj y
    exact ⟨HomotopyBicategory.homMk l, (nonempty_adjunction_iff hanti _ f).2 hy⟩
  · obtain ⟨y, hy⟩ := IntEnd.exists_right_adjoint
      (nerveElement (HomotopyBicategory.Hom.arrow f))
    obtain ⟨r, rfl⟩ := exists_nerveElement_eq b.obj a.obj y
    exact ⟨HomotopyBicategory.homMk r, (nonempty_adjunction_iff hanti f _).2 hy⟩
  · let a : HomotopyBicategory _ isNFoldSegal_doubleNerveSpace_intEnd :=
      ⟨(OrderHom.const (Fin 1) (MonoidChain.ofList [] 0) : Fin 1 →o MonoidChain IntEnd 0)⟩
    obtain ⟨f, hf⟩ := exists_nerveElement_eq a.obj a.obj IntEnd.double
    refine ⟨a, HomotopyBicategory.homMk f, fun ⟨g, ⟨e⟩⟩ => ?_⟩
    have h := le_antisymm (nerveElement_le_of_hom e.hom) (nerveElement_le_of_hom e.inv)
    rw [nerveElement_comp hanti, nerveElement_id,
      show nerveElement (HomotopyBicategory.Hom.arrow (HomotopyBicategory.homMk f)) = _ from hf]
      at h
    have h1 : 2 * (nerveElement (HomotopyBicategory.Hom.arrow g)).toOrderHom 1 = 1 :=
      congrArg (fun z : IntEnd => z.toOrderHom 1) h
    omega

end NonInvertible

section NotInvertible

/-- The 2-category of the unit and an object `Z` with `Z ⊗ Z = Z` has duals: every object,
`Z` as well, is dualizable, and every 1-morphism has both adjoints. -/
theorem hasDualsRec_zeroSquareGamma :
    HasDualsRec zeroSquareGamma isSymmetricMonoidalComplete_zeroSquareGamma := by
  refine ⟨fun x => ?_, fun k hk hk' => ?_⟩
  · have e : zeroSquareGamma ⋙ underlyingOne 2 = zeroSquareGamma ⋙ truncation 1 1 :=
      congrArg (zeroSquareGamma ⋙ ·) (underlyingOne_eq_truncation 1)
    have h : IsSymmetricMonoidal (zeroSquareGamma ⋙ truncation 1 1) := e ▸
      isSymmetricMonoidal_comp_underlyingOne isSymmetricMonoidalComplete_zeroSquareGamma
    exact (forall_isDualizable_iff_of_eq e _ h).2
      ((CobordismLow.DualLink.hasDuals_iff_forall_isDualizable h).1
        hasDuals_truncation_zeroSquareGamma) x
  · obtain rfl : k = 1 := by omega
    exact exists_adjunctions_zeroSquare

end NotInvertible

section TwoObjects

/-- The category `0 < 1` with identities in the second direction, as the arrows between the two
objects of a suspension. -/
abbrev suspendedArrow : NUpleSimplicialSpace.{u} 3 :=
  suspension.obj (ofSimplicial.obj (orderSpace (ULift.{u} Bool))).extension

/-- The suspension of the arrow is a 3-fold Segal space. -/
theorem isNFoldSegal_suspendedArrow : IsNFoldSegal suspendedArrow.{u} :=
  isNFoldSegal_suspension_comp_discrete
    ((initFunctor 1).op ⋙ (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙
      orderNerve (ULift.{u} Bool))
    (isCompleteNFoldSegal_extension_orderSpace (ULift.{u} Bool)).1

/-- An isomorphism carries a 1-morphism without a reverse to such a 1-morphism. -/
theorem not_admitsAdjointsRec_one_of_isIso {X Y : NUpleSimplicialSpace.{u} 2}
    (hX : IsNFoldSegal X) (φ : Y ⟶ X) [IsIso φ] {a b : Y.Obj}
    (hab : Nonempty (Y.homSpace a b).Obj) (hba : IsEmpty (Y.homSpace b a).Obj) :
    ¬ AdmitsAdjointsRec 1 X hX := by
  have hi : ∀ z, objMap (inv φ) (objMap φ z) = z := fun z =>
    congrArg (fun t : Y ⟶ Y => objMap t z) (IsIso.hom_inv_id φ)
  obtain ⟨e⟩ := hab
  refine not_admitsAdjointsRec_one_of_isEmpty_twoFold hX (a := objMap φ a) (b := objMap φ b)
    ⟨objMap (homSpaceMap φ a b) e⟩ ⟨fun f => ?_⟩
  have f' := objMap (homSpaceMap (inv φ) (objMap φ b) (objMap φ a)) f
  rw [hi, hi] at f'
  exact hba.false f'

/-- The recursion asks all spaces of morphisms, not only those from an object to itself: in the
suspension of the arrow the endomorphisms of each object admit adjoints, and between the two
objects there is a 2-morphism without an adjoint. -/
theorem not_admitsAdjointsRec_two_suspendedArrow :
    (∀ a : (suspendedArrow.{u}).Obj, AdmitsAdjointsRec 1 (suspendedArrow.homSpace a a)
        (isNFoldSegal_suspendedArrow.homSpace a a)) ∧
      ¬ AdmitsAdjointsRec 2 suspendedArrow.{u} isNFoldSegal_suspendedArrow := by
  refine ⟨fun a => ?_, fun h => ?_⟩
  · obtain ⟨i, rfl⟩ := exists_eq_suspensionPt _ a
    have := isIso_idHomMap_suspension
      (ofSimplicial.obj (orderSpace (ULift.{u} Bool))).extension i
    refine admitsAdjointsRec_one_of_isIso _ (inv (idHomMap suspendedArrow (suspensionPt _ i)))
      (fun K => hasConstantPaths_of_subsingleton fun j => ⟨point_obj_ext⟩)
      (fun K => (NatTrans.mono_iff_mono_app _).2 fun j => (CategoryTheory.mono_iff_injective _).2
        fun s t _ => point_obj_ext s t) fun a b h => ?_
    obtain rfl : a = b := point_obj_ext a b
    exact h
  · have := isIso_suspensionToHom (ofSimplicial.obj (orderSpace (ULift.{u} Bool))).extension
    let v : ULift.{u} Bool → (ofSimplicial.obj (orderSpace (ULift.{u} Bool))).extension.Obj :=
      fun p => orderNerve.vertex (P := ULift.{u} Bool) p
    exact not_admitsAdjointsRec_one_of_isIso (isNFoldSegal_suspendedArrow.homSpace _ _)
      (suspensionToHom (ofSimplicial.obj (orderSpace (ULift.{u} Bool))).extension)
      (a := v ⟨false⟩) (b := v ⟨true⟩)
      (nonempty_homSpace_extension_orderSpace (P := ULift.{u} Bool)
        (show (ULift.up false : ULift.{u} Bool) ≤ ⟨true⟩ from Bool.false_le _))
      ⟨fun f => absurd (le_of_homSpace_extension_orderSpace (P := ULift.{u} Bool) f)
        (show ¬ (ULift.up true : ULift.{u} Bool) ≤ ⟨false⟩ from fun h =>
          Bool.noConfusion (le_antisymm (show true ≤ false from h) (Bool.false_le _)))⟩
      (h (suspensionPt _ 0) (suspensionPt _ 1))

/-- The homotopy 2-category is read in every number of directions: in the suspension of the arrow,
which has three, the 1-morphisms from the first object to the second have no adjoint. -/
theorem not_admitsAdjointsRec_one_suspendedArrow :
    ¬ AdmitsAdjointsRec 1 suspendedArrow.{u} isNFoldSegal_suspendedArrow := by
  let Z := (ofSimplicial.obj (orderSpace (ULift.{u} Bool))).extension
  have := isIso_suspensionToHom Z
  exact not_admitsAdjointsRec_one_of_isEmpty (a := suspensionPt Z 0) (b := suspensionPt Z 1) _
    ⟨objMap (suspensionToHom Z) (orderNerve.vertex (P := ULift.{u} Bool) ⟨false⟩)⟩
    (isEmpty_homSpace_suspension_one_zero Z _)

end TwoObjects

section ThreeFold

/-- The double bar construction of the naturals with identity 3-morphisms. -/
noncomputable abbrev natThree : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3 :=
  (barGamma 2).obj (AddCommMonCat.of ℕ) ⋙ extensionFunctor 2

/-- It is symmetric monoidal complete. -/
theorem isSymmetricMonoidalComplete_natThree : IsSymmetricMonoidalComplete natThree :=
  isSymmetricMonoidalComplete_barGamma_two_extension ℕ fun _ _ => Nat.eq_zero_of_add_eq_zero_right

/-- In it every object is dualizable in the homotopy category. -/
theorem isDualizable_natThree (x : ((natThree ⋙ underlyingOne 3).obj (1 : ℕ)).Obj) :
    CobordismLow.IsDualizable
      (isSymmetricMonoidal_comp_underlyingOne isSymmetricMonoidalComplete_natThree) x :=
  (CobordismLow.DualLink.hasDuals_iff_forall_isDualizable _).1
    ⟨admitsAdjoints_one_deloopingSpace_barGamma_two_extension ℕ (firstIndexFunctor 3) fun _ => rfl,
      fun _ hk hk' => absurd hk' (by omega)⟩ x

/-- It admits adjoints for 1-morphisms. -/
theorem admitsAdjointsRec_one_natThree :
    AdmitsAdjointsRec 1 (natThree.obj (1 : ℕ))
      (isNFoldSegal_of_complete (isSymmetricMonoidalComplete_natThree.2 _)) :=
  exists_adjunctions_barGamma_two_extension ℕ

/-- It does not admit adjoints for 2-morphisms. -/
theorem not_admitsAdjointsRec_two_natThree :
    ¬ AdmitsAdjointsRec 2 (natThree.obj (1 : ℕ))
      (isNFoldSegal_of_complete (isSymmetricMonoidalComplete_natThree.2 _)) :=
  not_admitsAdjointsRec_two_barGamma_two_extension _

/-- Dualizable objects and adjoints for 1-morphisms are not duals in dimension three. -/
theorem not_hasDualsRec_natThree :
    ¬ HasDualsRec ((barGamma 2).obj (AddCommMonCat.of ℕ) ⋙ extensionFunctor 2)
      (isSymmetricMonoidalComplete_barGamma_two_extension ℕ
        fun _ _ => Nat.eq_zero_of_add_eq_zero_right) :=
  fun h => not_admitsAdjointsRec_two_natThree (h.2 2 (by omega) (by omega))

/-- In dimension three every object can be dualizable and every 1-morphism have adjoints without
the category having duals. -/
theorem isDualizable_and_admitsAdjointsRec_one_not_hasDualsRec_natThree :
    (∀ x : ((natThree ⋙ underlyingOne 3).obj (1 : ℕ)).Obj, CobordismLow.IsDualizable
        (isSymmetricMonoidal_comp_underlyingOne isSymmetricMonoidalComplete_natThree) x) ∧
      AdmitsAdjointsRec 1 (natThree.obj (1 : ℕ))
        (isNFoldSegal_of_complete (isSymmetricMonoidalComplete_natThree.2 _)) ∧
      ¬ HasDualsRec natThree isSymmetricMonoidalComplete_natThree :=
  ⟨isDualizable_natThree, admitsAdjointsRec_one_natThree, not_hasDualsRec_natThree⟩

end ThreeFold

section FourFold

/-- For the triple bar construction of the naturals with identity 4-morphisms the recursion takes
two steps: there are adjoints for 2-morphisms, as each is an identity, and none for 3-morphisms. -/
theorem admitsAdjointsRec_two_not_three_natFour
    (h : IsNFoldSegal
      (((barGamma 3).obj (AddCommMonCat.of ℕ) ⋙ extensionFunctor 3).obj (1 : ℕ))) :
    AdmitsAdjointsRec 2 (((barGamma 3).obj (AddCommMonCat.of ℕ) ⋙ extensionFunctor 3).obj (1 : ℕ))
        h ∧
      ¬ AdmitsAdjointsRec 3
        (((barGamma 3).obj (AddCommMonCat.of ℕ) ⋙ extensionFunctor 3).obj (1 : ℕ)) h :=
  ⟨admitsAdjointsRec_two_barGamma_three_extension h,
    not_admitsAdjointsRec_three_barGamma_three_extension h⟩

end FourFold

section Lines

/-- The double nerve of lines graded by a cancellative monoid admits adjoints for 1-morphisms
exactly when every degree is invertible. -/
theorem admitsAdjointsRec_one_lineNerveSpace_iff {A : Type u} [Monoid A] [IsCancelMul A] :
    AdmitsAdjointsRec (n := 2) 1 (lineNerveSpace A) (isNFoldSegal_lineNerveSpace A) ↔
      ∀ x : A, IsUnit x := by
  constructor
  · intro h x
    let o : (lineNerveSpace A).Obj :=
      (show LineCell A 0 0 from lineNerve.point (MonoidChain.ofList ([] : List A) 0))
    obtain ⟨f, rfl⟩ := lineDegree_surjective o o x
    obtain ⟨-, r, hr⟩ := h ⟨o⟩ ⟨o⟩ (HomotopyBicategory.homMk f)
    obtain ⟨h₁, h₂⟩ := (nonempty_lineAdjunction_iff _ r).1 hr
    exact ⟨⟨_, _, h₁, h₂⟩, rfl⟩
  · intro h a b f
    obtain ⟨x, hx⟩ := h (lineDegree (HomotopyBicategory.Hom.arrow f))
    obtain ⟨g, hg⟩ := lineDegree_surjective b.obj a.obj ↑x⁻¹
    exact ⟨⟨HomotopyBicategory.homMk g, (nonempty_lineAdjunction_iff _ f).2
        ⟨by rw [← hx]; exact hg ▸ x.inv_mul, by rw [← hx]; exact hg ▸ x.mul_inv⟩⟩,
      ⟨HomotopyBicategory.homMk g, (nonempty_lineAdjunction_iff f _).2
        ⟨by rw [← hx]; exact hg ▸ x.mul_inv, by rw [← hx]; exact hg ▸ x.inv_mul⟩⟩⟩

/-- The triangle identities matter: for the lines graded by the natural numbers every 1-morphism
has 2-morphisms of the shapes of a unit and a counit on both sides, and still not every one has
adjoints. -/
theorem not_admitsAdjointsRec_one_lineNerveSpace_nat :
    (∀ (a b : HomotopyBicategory (lineNerveSpace (Multiplicative ℕ))
          (isNFoldSegal_lineNerveSpace _)) (f : a ⟶ b),
        (∃ l : b ⟶ a, Nonempty (𝟙 b ⟶ l ≫ f) ∧ Nonempty (f ≫ l ⟶ 𝟙 a)) ∧
          ∃ r : b ⟶ a, Nonempty (𝟙 a ⟶ f ≫ r) ∧ Nonempty (r ≫ f ⟶ 𝟙 b)) ∧
      ¬ AdmitsAdjointsRec (n := 2) 1 (lineNerveSpace (Multiplicative ℕ))
        (isNFoldSegal_lineNerveSpace _) := by
  refine ⟨fun a b f => ?_, fun h => ?_⟩
  · obtain ⟨g, -⟩ := lineDegree_surjective b.obj a.obj (1 : Multiplicative ℕ)
    exact ⟨⟨HomotopyBicategory.homMk g, nonempty_unit_counit _ f⟩,
      HomotopyBicategory.homMk g, nonempty_unit_counit f _⟩
  · have := isUnit_iff_eq_one.1
      (admitsAdjointsRec_one_lineNerveSpace_iff.1 h (Multiplicative.ofAdd 1))
    exact one_ne_zero (ofAdd_eq_one.1 this)

/-- The lines graded by the natural numbers are a complete 2-fold Segal space, so the previous
example is of the kind of the definition. -/
theorem isCompleteNFoldSegal_lineNerveSpace_nat :
    IsCompleteNFoldSegal (lineNerveSpace (Multiplicative ℕ)) :=
  isCompleteNFoldSegal_lineNerveSpace fun _ _ h => (mul_eq_one.1 h).1

/-- For the lines graded by the integers there are adjoints, although the 2-category is not
thin. -/
theorem admitsAdjointsRec_one_lineNerveSpace_int :
    AdmitsAdjointsRec (n := 2) 1 (lineNerveSpace (Multiplicative ℤ))
      (isNFoldSegal_lineNerveSpace _) :=
  admitsAdjointsRec_one_lineNerveSpace_iff.2 fun x => Group.isUnit x

end Lines

end CobordismLurie
