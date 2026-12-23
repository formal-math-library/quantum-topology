/-
What it means to multiply discs beside the marked plane by a tensor product.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Existence.MarkedModules
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedMulBesideEquivalence
import Canon.Bridge.Proofs.InfinityCat.Rectification.EquivalentEdges

/-!
# The multiplication of discs beside the marked plane

A symmetric monoidal functor on marked discs is determined on several discs by its values on single
ones. So it multiplies discs beside the marked plane as it multiplies discs.

## Main results

* `FactorizationHomology.sendsMulBesideMarkedToTensor_iff_forall`: the choice of the two triangles
  does not matter.
* `FactorizationHomology.exists_sendsMulBesideMarkedToTensor_iff`: up to natural equivalence the
  condition says that the value at the marked plane is `M` and that discs are multiplied by the
  tensor product of `A`.
-/

universe w

open CategoryTheory MonoidalCategory Simplicial Opposite InfinityCat InfinityCat.OperadicNerve
  PrTensor PrTensor.PrOp.Fam

noncomputable section

namespace FactorizationHomology

open Bridge MarkedPointSurface Mkd2Op Bridge.CellMap

variable {k : Type w} [CommRing k] {H : (Disk2MkdOp.{w + 1}).toSSet ⟶ PrOp.{w} k}
  {A M : Pr.{w, w, w+1} k} [MonoidalCategory A.carrier]

/-- **The choice of the triangles does not matter**: there is exactly one pair. -/
theorem sendsMulBesideMarkedToTensor_iff_forall : SendsMulBesideMarkedToTensor H A M ↔
    ∀ x y : (Disk2MkdOp.{w + 1}).toSSet _⦋2⦌, IsMulBesideLifts x.1 y.1 →
      PrOp.IsTensorBeside A M (H.app _ x) (H.app _ y) := by
  constructor
  · rintro ⟨x, y, hxy, h⟩ x' y' hxy'
    obtain rfl := Subtype.ext (hxy.1.unique hxy'.1)
    obtain rfl := Subtype.ext (hxy.2.unique hxy'.2)
    exact h
  · intro h
    have e := isMulBesideLifts_disks (h₃ := isPlanes_triple.{w}) (h₂ := isPlanes_pair)
      (h₂' := isPlanes_twoPlanes) (h₁ := isPlanes_plane)
    exact ⟨_, _, e, h _ _ e⟩

namespace Bridge

/-- Morphisms of marked families with equal components. -/
theorem heq_of_components {m n : ℕ} {P P' : Fin m → MarkedPointSurface.{w}}
    {Q Q' : Fin n → MarkedPointSurface.{w}} (hP : ∀ i, P i = P' i) (hQ : ∀ j, Q j = Q' j)
    (F : @Quiver.Hom Families.{w} _ ⟨m, P⟩ ⟨n, Q⟩) (F' : @Quiver.Hom Families.{w} _ ⟨m, P'⟩ ⟨n, Q'⟩)
    (h : ∀ i, ∃ (j : Fin n) (c : P i ⟶ Q j) (c' : P' i ⟶ Q' j), F.1 i = Sum.inr ⟨j, c⟩ ∧
      F'.1 i = Sum.inr ⟨j, c'⟩ ∧ c ≍ c') : F ≍ F' := by
  obtain rfl : P = P' := funext hP
  obtain rfl : Q = Q' := funext hQ
  refine heq_of_eq (Subtype.ext (funext fun i => ?_))
  obtain ⟨j, c, c', h₁, h₂, h₃⟩ := h i
  obtain rfl := eq_of_heq h₃
  exact h₁.trans h₂.symm

theorem edge_congr_of_heq {X X' Y Y' : Families.{w}} (hX : X = X') (hY : Y = Y') {F : X ⟶ Y}
    {F' : X' ⟶ Y'} (h : F ≍ F') : edge F = edge F' := by
  subst hX hY
  rw [eq_of_heq h]

/-- The multiplication of two planes is that of discs without marked point. -/
theorem edgeOfPlanes_planesMulHom :
    (edgeOfPlanes (hX := isPlanes_twoPlanes) (hY := isPlanes_plane) planesMulHom.{w + 1}).edge =
      unmarkedDiscs.app _ (Disk2Op.embeddingEdge Disk2Op.mulMap) := by
  refine Subtype.ext (Subtype.ext (Eq.trans ?_ (unmarkedNerveMap_edge _).symm))
  refine edge_congr_of_heq (congrArg (Sigma.mk 2) (funext fun i => by fin_cases i <;> rfl)) rfl ?_
  refine heq_of_components (fun i => by fin_cases i <;> rfl) (fun _ => rfl) _ _ fun i => ?_
  fin_cases i
  · exact ⟨(0 : Fin 1), _, _, rfl, rfl, HEq.rfl⟩
  · exact ⟨(0 : Fin 1), _, _, rfl, rfl, HEq.rfl⟩

theorem CellMap.isOverEquiv_eqToHom {X Y : PrOp.Fam.{w} k} (h : X = Y) :
    IsOverEquiv (eqToHom h) := by
  subst h
  exact ⟨isEquiv_id _, rfl, (PrOp.Fam.indexFunctor k).map_id _⟩

theorem CellMap.ofHom_obj_eq {K : SSet.{w + 2}} (F : K ⟶ PrOp.{w} k) {v : K _⦋0⦌}
    {X : PrOp.Fam.{w} k} (h : F.app _ v = PrOp.vertex X) : (ofHom F).obj v = X :=
  congrArg Arr.src (arr_eq_of_app_edge F (SSet.Edge.id v) (𝟙 X)
    ((SSet.σ_naturality_apply F 0 v).trans ((congrArg _ h).trans (PrOp.σ_zero_vertex X))))

/-- A map naturally equivalent to a symmetric monoidal functor is one. -/
theorem isSymMonFunctor_of_equivalent {H' : (Disk2MkdOp.{w + 1}).toSSet ⟶ PrOp.{w} k}
    (hH : IsSymMonFunctor ((Disk2MkdOp.{w + 1}).ι ≫ (Mkd2Op.{w + 1}).2) (PrOp.proj k) H)
    (h : AreNaturallyEquivalentOver (PrOp.proj k) H H') :
    IsSymMonFunctor ((Disk2MkdOp.{w + 1}).ι ≫ (Mkd2Op.{w + 1}).2) (PrOp.proj k) H' := by
  refine ⟨?_, fun x hx => h.isCoCartesianEdge h.innerFibration (hH.2 x hx)⟩
  obtain ⟨-, G, -, h₁, hG, -⟩ := h
  exact (congrArg (· ≫ PrOp.proj k) h₁).symm.trans ((Category.assoc _ _ _).trans
    ((congrArg (SSet.ι₁ ≫ ·) hG).trans ((SSet.ι₁_fst_assoc _ _).trans hH.1)))

/-- The first member of a pair is determined by a universal morphism that keeps it. -/
theorem exists_isOverEquiv_single {M A : Pr.{w, w, w+1} k} {X Y : PrOp.Fam.{w} k}
    (hX : X = pair M A) (hY : Y.1 = 1) (g : X ⟶ Y) (hu : IsUniversalHom g)
    (hi : ∀ i j, PrOp.Fam.Hom.index g i = some j ↔ i.val = 0) :
    ∃ L : Y ⟶ single M, IsOverEquiv L := by
  subst hX
  obtain ⟨C, rfl⟩ : ∃ C, Y = PrOp.Fam.single C := by
    clear hu hi g
    obtain ⟨n, Q⟩ := Y
    obtain rfl : n = 1 := hY
    exact ⟨Q 0, congrArg (Sigma.mk 1) (funext fun j => congrArg Q (Subsingleton.elim j 0))⟩
  obtain ⟨h, ⟨h₀, hh⟩, -⟩ := Hom.existsUnique_proj_comp_eq (pair M A) 0 g fun (i : Fin 2) => by
    fin_cases i
    · exact (hi _ 0).2 rfl
    · cases e : PrOp.Fam.Hom.index g (1 : Fin 2) with
      | none => exact e
      | some j => exact absurd ((hi _ j).1 e) (show ¬ (1 : ℕ) = 0 by decide)
  have hu' : IsUniversalHom h := isUniversalHom_of_cancel (isUniversalHom_proj (pair M A) 0) hu
    (eqToHom hh.symm)
  have h₀' (i : Fin 1) : PrOp.Fam.Hom.index h i = some i := by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact h₀
  obtain ⟨L, hL, ⟨a⟩⟩ := exists_inverse_of_isUniversalHom hu' (Equiv.refl (Fin 1)) h₀'
  exact ⟨L, isEquiv_of_isUniversalHom (isUniversalHom_of_cancel hu' isUniversalHom_id
    (Groupoid.inv a)) (Equiv.refl (Fin 1)) hL, rfl, funext hL⟩

/-- The marked plane, two planes and a plane. -/
def threeVertices (i : Fin 3) : (Disk2MkdOp.{w + 1}).toSSet _⦋0⦌ :=
  match i with
  | 0 => markedDisc
  | 1 => vPlanes
  | 2 => vPlane

theorem threeVertices_injective : Function.Injective threeVertices.{w} := by
  have key : markedDisc.{w} ≠ vPlane := fun h => by
    have e := congrArg (fun F : Families.{w + 1} => ∀ i, (F.2 i).marks = ∅)
      (fam_eq_of_vertexOfPlanes_eq h)
    have h' : ∀ i, ((markedOne plane.{w + 1}).fam.2 i).marks = ∅ := fun i => by
      fin_cases i; rfl
    exact Finset.singleton_ne_empty _ ((cast e.symm h') (0 : Fin 1))
  have hc (i : Fin 3) : (family (threeVertices.{w} i).1.1).1 = ![1, 2, 1] i := by
    fin_cases i <;> rfl
  intro i j h
  have e := (hc i).symm.trans ((congrArg (fun z => (family z.1.1).1) h).trans (hc j))
  clear hc
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact absurd e (by decide)
    | exact absurd h key
    | exact absurd h.symm key

end Bridge

/-- **What multiplying beside the marked plane means.**  Let `H` be a symmetric monoidal functor on
marked discs.  Up to natural equivalence over pointed finite sets it satisfies
`SendsMulBesideMarkedToTensor` exactly when its value at the marked plane is `M`, its value at the
plane is `A`, and the multiplication of two discs goes to a functor isomorphic to the tensor
product of `A`. -/
theorem exists_sendsMulBesideMarkedToTensor_iff
    (hH : IsSymMonFunctor ((Disk2MkdOp.{w + 1}).ι ≫ (Mkd2Op.{w + 1}).2) (PrOp.proj k) H) :
    (∃ H', AreNaturallyEquivalentOver (PrOp.proj k) H H' ∧ SendsMulBesideMarkedToTensor H' A M) ↔
      ∃ H', AreNaturallyEquivalentOver (PrOp.proj k) H H' ∧ H'.app _ markedDisc = PrOp.pt M ∧
        ∃ (hA : IsCocontinuousMultilinear k (uncurry₂ (curriedTensor A.carrier)))
          (m : pair A A ⟶ single A),
          H'.app _ (unmarkedDiscs.app _ (Disk2Op.embeddingEdge Disk2Op.mulMap)) = PrOp.edge m ∧
            Nonempty (m ≅ PrOp.Fam.tensorHom A hA) := by
  let g' : SSet.Edge vPlanes vPlane := edgeOfPlanes planesMulHom.{w + 1}
  constructor
  · rintro ⟨H', e, h⟩
    have hs := isSymMonFunctor_of_equivalent hH e
    let D := ofHom H'
    let tx := triangleOfPlanes (hX := isPlanes_triple) (hY := isPlanes_pair) (hZ := isPlanes_plane)
      markedMulBeside.{w + 1} (inertTo (markedPair markedPlane plane) (1 : Fin 2))
    let ty := triangleOfPlanes (hX := isPlanes_triple) (hY := isPlanes_twoPlanes)
      (hZ := isPlanes_plane) (keepLastTwo markedPlane plane plane) planesMulHom.{w + 1}
    obtain ⟨hA, hx, hy⟩ := sendsMulBesideMarkedToTensor_iff_forall.1 h tx.simplex ty.simplex
      isMulBesideLifts_disks
    have hx' := arr_eq_of_app_edge H' (edgeOfPlanes (hX := isPlanes_triple) (hY := isPlanes_pair)
      markedMulBeside) (actionTensorHom A M hA) ((congrArg (H'.app _) tx.d₂).symm.trans
        ((SSet.δ_naturality_apply H' 2 _).trans ((congrArg _ hx).trans
          (PrOp.δ_two_triangle _ _ _))))
    have hy' := arr_eq_of_app_edge H' g' (PrOp.Fam.tensorHom A hA)
      ((congrArg (H'.app _) ty.d₀).symm.trans
        ((SSet.δ_naturality_apply H' 0 _).trans ((congrArg _ hy).trans
          (PrOp.δ_zero_triangle _ _ _))))
    obtain ⟨-, hn, -⟩ := index_ofHom (hX := isPlanes_pair) (hY := isPlanes_markedPlane) hs.1
      (keepFirstOfPair markedPlane plane)
    obtain ⟨Lm, hm⟩ := exists_isOverEquiv_single (congrArg Arr.tgt hx') hn
      (D.map (edgeOfPlanes (hX := isPlanes_pair) (hY := isPlanes_markedPlane)
        (keepFirstOfPair markedPlane plane)) ≫ 𝟙 _)
      (isUniversalHom_comp (isUniversalHom_ofHom hs (isCoCartesianEdge_keepFirstOfPair _ _))
        isUniversalHom_id (𝟙 _)) (index_keepFirstOfPair hs.1 (isOverEquiv_eqToHom rfl))
    have key : ∀ {X Y : PrOp.Fam.{w} k} (u : X ⟶ Y) {t : pair A A ⟶ single A},
        (⟨X, Y, u⟩ : Arr k) = ⟨pair A A, single A, t⟩ → ∃ (Lp : X ⟶ pair A A) (Lc : Y ⟶ single A),
          IsOverEquiv Lp ∧ IsOverEquiv Lc ∧ ∀ m : pair A A ⟶ single A,
            Nonempty (Lp ≫ m ⟶ u ≫ Lc) → Nonempty (m ≅ t) := by
      intro X Y u t h
      cases h
      exact ⟨𝟙 _, 𝟙 _, isOverEquiv_eqToHom rfl, isOverEquiv_eqToHom rfl, fun m ⟨a⟩ =>
        ⟨(Groupoid.isoEquivHom _ _).symm (eqToHom (Category.id_comp m).symm ≫ a ≫
          eqToHom (Category.comp_id _))⟩⟩
    obtain ⟨Lp, Lc, hp, hc, hpc⟩ := key _ hy'
    let Z : Fin 3 → PrOp.Fam.{w} k := ![single M, pair A A, single A]
    let L : ∀ i, D.obj (threeVertices.{w} i) ⟶ Z i := fun (i : Fin 3) => match i with
      | 0 => Lm
      | 1 => Lp
      | 2 => Lc
    obtain ⟨F, hF, hF'⟩ := exists_replaced_vertices H' threeVertices_injective (Z := Z) L
      fun (i : Fin 3) => match i with
        | 0 => hm
        | 1 => hp
        | 2 => hc
    obtain ⟨u, hu, -⟩ := hF' (i := 0) (j := 0) (SSet.Edge.id markedDisc)
    obtain ⟨m, hm', a⟩ := hF' (i := 1) (j := 2) g'
    refine ⟨F, e.trans_of_nerve hF, ?_, hA, m,
      (congrArg (F.app _) edgeOfPlanes_planesMulHom).symm.trans hm', hpc m a⟩
    exact (congrArg (F.app _) (SSet.Edge.id markedDisc).src_eq.symm).trans
      ((SSet.δ_naturality_apply F 1 _).trans ((congrArg _ hu).trans (PrOp.δ_one_edge u)))
  · rintro ⟨H', e, hm, hA, m, hmul, ⟨i⟩⟩
    have key : ∀ {X Y : PrOp.Fam.{w} k} (u : X ⟶ Y), (⟨X, Y, u⟩ : Arr k) = ⟨pair A A, single A, m⟩ →
        ∃ (Lp : X ⟶ pair A A) (Lc : Y ⟶ single A), IsOverEquiv Lp ∧ IsOverEquiv Lc ∧
          Nonempty (u ≫ Lc ⟶ Lp ≫ PrOp.Fam.tensorHom A hA) := by
      intro X Y u h
      cases h
      exact ⟨𝟙 _, 𝟙 _, isOverEquiv_eqToHom rfl, isOverEquiv_eqToHom rfl,
        ⟨eqToHom (Category.comp_id _) ≫ i.hom ≫ eqToHom (Category.id_comp _).symm⟩⟩
    obtain ⟨Lp, Lc, hp, hc, ⟨μ⟩⟩ := key _ (arr_eq_of_app_edge H' g' m
      ((congrArg (H'.app _) edgeOfPlanes_planesMulHom).trans hmul))
    obtain ⟨F, hF, h⟩ := exists_sendsMulBesideMarkedToTensor_of_equiv
      (isSymMonFunctor_of_equivalent hH e) hA (isOverEquiv_eqToHom (ofHom_obj_eq H' hm)) hc hp μ
    exact ⟨F, e.trans_of_nerve hF, h⟩

end FactorizationHomology

end
