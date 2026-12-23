import Canon.Lemmas.DerivedGeometry.EtaleLift.SquareHomology
import Canon.Lemmas.DerivedGeometry.EtaleLift.ZeroHomologyMap
import Canon.Lemmas.DerivedGeometry.AnimatedDG.MappingInvariance
import Canon.Lemmas.InfinityCat.CoherentBoundaryLifting

/-!
# Étale cells are homotopy coCartesian over `H₀`

Let `ι : R → E` be an extension by square cells whose Jacobian is invertible in `H₀(E)`.  For
every semifree `S` the space `Map(E, S)` is the homotopy fibre product of `Map(R, S)` and the set
of ring maps `H₀(E) → H₀(S)` over `H₀(R) → H₀(S)`: the morphism of semifree algebras given by `ι`
is homotopy coCartesian for `H₀`, so its edge of the infinity-category is coCartesian over the
nerve of commutative algebras.

* `DerivedGeometry.semifreeHom`: the morphism of semifree algebras of a map of algebras.
* `DerivedGeometry.SquareExtension.isHomotopyCoCartesian`: the statement on mapping spaces.
* `DerivedGeometry.dgAlgebraPiZero`: the map to the nerve of commutative algebras.
* `DerivedGeometry.SquareExtension.isCoCartesianEdge`: the edge is coCartesian.
-/

universe u

open CategoryTheory Simplicial Opposite SimplicialCategory SSet MvPolynomial

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {R E : (semifreeAlgebras k).Obj}

/-- The morphism of semifree algebras given by a map of dg algebras. -/
noncomputable def semifreeHom (ι : R.1 ⟶ E.1) : R ⟶ E :=
  ⟨tensorFormsHom ι, fun _ _ =>
    (CommDGAlgCat.tensorRight_tensorMap ι (𝟙 _)).trans (Category.id_comp _)⟩

/-- Composition with the morphism of `ι` is composition with `ι` on the underlying maps. -/
theorem underlyingMap_sPrecomp (ι : R.1 ⟶ E.1) (Z : (semifreeAlgebras k).Obj)
    (d : SimplexCategoryᵒᵖ) (y : (sHom E Z).obj d) :
    underlyingMap ((CoherentNerve.sPrecomp (semifreeHom ι) Z).app d y).1 =
      ι ≫ underlyingMap y.1 := by
  show constants R.1 d ≫ CommDGAlgCat.tensorMap ι (𝟙 _) ≫ y.1.app d (𝟙 d) =
    ι ≫ constants E.1 d ≫ y.1.app d (𝟙 d)
  exact ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ y.1.app d (𝟙 d)) (CommDGAlgCat.tensorLeft_tensorMap ι (𝟙 _)))).trans
      (Category.assoc _ _ _)

/-- The underlying map of a face or degeneracy of a simplex of a mapping space. -/
theorem underlyingMap_sHom_map {X Y : (semifreeAlgebras k).Obj} {d d' : SimplexCategoryᵒᵖ}
    (θ : d ⟶ d') (φ : (sHom X Y).obj d) :
    underlyingMap ((sHom X Y).map θ φ).1 = underlyingMap φ.1 ≫ (tensorForms Y.1).map θ :=
  underlyingMap_map θ φ.1

section

variable [Algebra ℚ k]

/-- A vertex of a mapping space lies over a map on `H₀` as soon as it does on the constants. -/
theorem semifreeZeroHomology_map_vertex_eq {X Y : (semifreeAlgebras k).Obj}
    (φ : (sHom X Y) _⦋0⦌) (β : (semifreeZeroHomology k).obj X ⟶ (semifreeZeroHomology k).obj Y)
    (h : ∀ c, CommDGAlgCat.toZeroHomology _ (CommDGAlgCat.zeroCyclesMap (underlyingMap φ.1) c) =
      β.hom (CommDGAlgCat.toZeroHomology _
        (CommDGAlgCat.zeroCyclesMap (constants X.1 (op ⦋0⦌)) c))) :
    (semifreeZeroHomology k).map ((homEquiv' X Y).symm φ) = β := by
  rw [semifreeZeroHomology_map_vertex]
  refine CommAlgCat.hom_ext (CommDGAlgCat.zeroHomology_hom_ext fun a => ?_)
  obtain ⟨c, hc⟩ := exists_constant_sub_mem_zeroBoundaries X.1 _ a
  rw [(CommDGAlgCat.toZeroHomology_eq_iff (a := a)).2 hc]
  exact (CommDGAlgCat.zeroHomologyMap_toZeroHomology _ _).trans (h c)

end

/-- The classes of the constants under a vertex over a map on `H₀`. -/
theorem toZeroHomology_underlyingMap {X Y : (semifreeAlgebras k).Obj} {φ : (sHom X Y) _⦋0⦌}
    {β : (semifreeZeroHomology k).obj X ⟶ (semifreeZeroHomology k).obj Y}
    (h : CoherentNerve.Over (semifreeZeroHomology k) β φ) (c : CommDGAlgCat.zeroCycles X.1) :
    CommDGAlgCat.toZeroHomology _ (CommDGAlgCat.zeroCyclesMap (underlyingMap φ.1) c) =
      β.hom (CommDGAlgCat.toZeroHomology _
        (CommDGAlgCat.zeroCyclesMap (constants X.1 (op ⦋0⦌)) c)) := by
  rw [← (CoherentNerve.over_zero_iff _ _ _).1 h, semifreeZeroHomology_map_vertex]
  exact (CommDGAlgCat.zeroHomologyMap_toZeroHomology _ _).symm

variable [Algebra ℚ k]

namespace SquareExtension

variable {n : ℕ} {f : Fin n → MvPolynomial (Fin n) (CommDGAlgCat.zeroCycles R.1)} {ι : R.1 ⟶ E.1}

/-- A map on `H₀` lifts to a map of algebras under a given one. -/
theorem exists_vertex_lift (P : SquareExtension ι f) {Z : (semifreeAlgebras k).Obj}
    (β : (semifreeZeroHomology k).obj E ⟶ (semifreeZeroHomology k).obj Z) (φ : (sHom R Z) _⦋0⦌)
    (hφ : CoherentNerve.Over (semifreeZeroHomology k)
      ((semifreeZeroHomology k).map (semifreeHom ι) ≫ β) φ) :
    ∃ ψ : (sHom E Z) _⦋0⦌, ι ≫ underlyingMap ψ.1 = underlyingMap φ.1 ∧
      CoherentNerve.Over (semifreeZeroHomology k) β ψ := by
  let T := (tensorForms Z.1).obj (op ⦋0⦌)
  let β' : ((tensorForms E.1).obj (op ⦋0⦌)).zeroHomology →ₐ[k] T.zeroHomology := β.hom
  let ξ : CommDGAlgCat.zeroCycles E.1 →ₐ[k] T.zeroHomology :=
    β'.comp ((CommDGAlgCat.toZeroHomology _).comp
      (CommDGAlgCat.zeroCyclesMap (constants E.1 (op ⦋0⦌))))
  have hξι : ∀ c, CommDGAlgCat.toZeroHomology T
      (CommDGAlgCat.zeroCyclesMap (underlyingMap φ.1) c) =
        ξ (CommDGAlgCat.zeroCyclesMap ι c) := fun c => by
    refine (toZeroHomology_underlyingMap hφ c).trans (congrArg β' ?_)
    refine (CommDGAlgCat.zeroHomologyMap_toZeroHomology _ _).trans
      (congrArg (CommDGAlgCat.toZeroHomology _) (Subtype.ext ?_))
    exact congrArg (fun g : R.1 ⟶ (tensorForms E.1).obj (op ⦋0⦌) => g.hom.toAlgHom c.1)
      (CommDGAlgCat.tensorLeft_tensorMap ι (𝟙 _))
  have hξ : ∀ a ∈ CommDGAlgCat.zeroBoundaries E.1, ξ a = 0 := fun a ha => by
    refine (congrArg β' (Ideal.Quotient.eq_zero_iff_mem.2 ?_)).trans (map_zero β')
    exact CommDGAlgCat.zeroCyclesMap_mem_zeroBoundaries _ ha
  choose a ha using fun i => Ideal.Quotient.mk_surjective (ξ (P.x i))
  have hf : ∀ l, eval₂ (CommDGAlgCat.zeroCyclesMap (underlyingMap φ.1)).toRingHom a (f l) ∈
      CommDGAlgCat.zeroBoundaries T := fun l => by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    refine Eq.trans ?_ (hξ (eval₂ (CommDGAlgCat.zeroCyclesMap ι).toRingHom P.x (f l))
      ⟨(P.y l).1, (P.y l).2, P.d_y l⟩)
    refine Eq.trans (eval₂_comp_left (Ideal.Quotient.mk _) _ a (f l)) ?_
    refine Eq.trans ?_ (eval₂_comp_left ξ.toRingHom _ P.x (f l)).symm
    congr 1
    · exact RingHom.ext hξι
    · exact funext ha
  obtain ⟨h, h₁, h₂⟩ := P.exists_map T (underlyingMap φ.1) a hf
  let ψ : (sHom E Z) _⦋0⦌ := (mapsUnderFormsEquiv E.1 Z.1 (op ⦋0⦌)).symm h
  have hψ : underlyingMap ψ.1 = h := (mapsUnderFormsEquiv E.1 Z.1 (op ⦋0⦌)).apply_symm_apply h
  refine ⟨ψ, by rw [hψ, h₁], (CoherentNerve.over_zero_iff _ _ _).2 ?_⟩
  refine semifreeZeroHomology_map_vertex_eq ψ β fun c => ?_
  rw [hψ]
  refine DFunLike.congr_fun (P.zeroHomology_hom_ext R.2 E.2
    (φ := (CommDGAlgCat.toZeroHomology T).comp (CommDGAlgCat.zeroCyclesMap h)) (φ' := ξ)
    (fun a ha => Ideal.Quotient.eq_zero_iff_mem.2
      (CommDGAlgCat.zeroCyclesMap_mem_zeroBoundaries h ha)) hξ (fun c => ?_) fun i => ?_) c
  · refine Eq.trans ?_ (hξι c)
    rw [← h₁]
    rfl
  · show CommDGAlgCat.toZeroHomology T (CommDGAlgCat.zeroCyclesMap h (P.x i)) = _
    rw [h₂]
    exact ha i

/-- An extension by square cells with invertible Jacobian is homotopy coCartesian for `H₀`. -/
theorem isHomotopyCoCartesian (P : SquareExtension ι f) {t : CommDGAlgCat.zeroCycles E.1}
    (ht : t * P.jacobian - 1 ∈ CommDGAlgCat.zeroBoundaries E.1) :
    CoherentNerve.IsHomotopyCoCartesian (semifreeZeroHomology k) (semifreeHom ι) := by
  have : ∀ Z : (semifreeAlgebras k).Obj, KanComplex (sHom R Z) := fun Z =>
    kanComplex_mapsUnderForms Z.1 R.2
  refine CoherentNerve.isHomotopyCoCartesian_of_boundary_lift _
    isConstantOnEdges_semifreeZeroHomology _ fun Z β N g σ hg hσ hgσ => ?_
  obtain _ | m := N
  · obtain ⟨ψ, hψ, hψo⟩ := P.exists_vertex_lift β (SSet.yonedaEquiv σ) (hσ _ _)
    refine ⟨SSet.yonedaEquiv.symm ψ, boundary.hom_ext₀, SSet.yonedaEquiv.injective ?_, fun d s => ?_⟩
    · rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      apply (mapsUnderFormsEquiv R.1 Z.1 (op ⦋0⦌)).injective
      exact (underlyingMap_sPrecomp ι Z _ ψ).trans hψ
    · obtain ⟨θ, rfl⟩ := stdSimplex.objEquiv.symm.surjective s
      rw [show (SSet.yonedaEquiv.symm ψ).app d (stdSimplex.objEquiv.symm θ) =
        (sHom E Z).map θ.op ψ from rfl]
      exact hψo.map _
  · let h : Fin (m + 2) → (E.1 ⟶ (tensorForms Z.1).obj (op ⦋m⦌)) := fun j =>
      underlyingMap (SSet.yonedaEquiv (boundary.ι j ≫ g)).1
    have hι : ∀ j, ι ≫ h j = underlyingMap (SSet.yonedaEquiv σ).1 ≫
        (tensorForms Z.1).map (SimplexCategory.δ j).op := fun j => by
      refine (underlyingMap_sPrecomp ι Z _ _).symm.trans
        ((congrArg (fun x : (sHom R Z) _⦋m⦌ => underlyingMap x.1) ?_).trans
          (underlyingMap_sHom_map _ _))
      rw [← SSet.yonedaEquiv_comp, Category.assoc, hgσ, boundary.ι_ι_assoc,
        stdSimplex.yonedaEquiv_δ_comp]
      rfl
    have hsphere : ∀ (p : ℕ) (g' : (∂Δ[p + 2] : SSet.{u}) ⟶ sHom E Z) (i j : Fin (p + 2)),
        i ≤ j →
          underlyingMap (SSet.yonedaEquiv (boundary.ι j.succ ≫ g')).1 ≫
              (tensorForms Z.1).map (SimplexCategory.δ i).op =
            underlyingMap (SSet.yonedaEquiv (boundary.ι i.castSucc ≫ g')).1 ≫
              (tensorForms Z.1).map (SimplexCategory.δ j).op := fun p g' i j hij => by
      refine (underlyingMap_sHom_map (SimplexCategory.δ i).op _).symm.trans
        (Eq.trans ?_ (underlyingMap_sHom_map (SimplexCategory.δ j).op _))
      refine congrArg (fun x : (sHom E Z) _⦋p⦌ => underlyingMap x.1) ?_
      refine (stdSimplex.yonedaEquiv_δ_comp _ i).symm.trans
        (Eq.trans ?_ (stdSimplex.yonedaEquiv_δ_comp _ j))
      rw [← Category.assoc, ← Category.assoc]
      congr 2
      rw [← cancel_mono ∂Δ[p + 2].ι, Category.assoc, Category.assoc, boundary.ι_ι, boundary.ι_ι]
      exact ((SSet.stdSimplex.map_comp _ _).symm.trans
        ((congrArg SSet.stdSimplex.map (SimplexCategory.δ_comp_δ hij)).trans
          (SSet.stdSimplex.map_comp _ _)))
    have hx : ∀ i, IsSphere (A := additiveGroups (cycleAlgebra Z.1))
        fun j => P.valueX Z.1 (h j) i := fun i => by
      cases m with
      | zero => trivial
      | succ p =>
        exact fun a b hab => Subtype.ext (congrArg
          (fun w : E.1 ⟶ (tensorForms Z.1).obj (op ⦋p⦌) => w.hom.toAlgHom (P.x i).1)
          (hsphere p g a b hab))
    have hy : ∀ i, IsSphere fun j => P.valueY Z.1 (h j) i := fun i => by
      cases m with
      | zero => trivial
      | succ p =>
        exact fun a b hab => Subtype.ext (congrArg
          (fun w : E.1 ⟶ (tensorForms Z.1).obj (op ⦋p⦌) => w.hom.toAlgHom (P.y i).1)
          (hsphere p g a b hab))
    have hclass : ∀ j i, CommDGAlgCat.toZeroHomology _ (CommDGAlgCat.zeroCyclesMap
        (h j ≫ (tensorForms Z.1).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0).op) (P.x i)) =
        β.hom (CommDGAlgCat.toZeroHomology _
          (CommDGAlgCat.zeroCyclesMap (constants E.1 (op ⦋0⦌)) (P.x i))) := fun j i => by
      refine Eq.trans (congrArg (fun w => CommDGAlgCat.toZeroHomology _
        (CommDGAlgCat.zeroCyclesMap w (P.x i))) (underlyingMap_sHom_map _ _).symm) ?_
      exact toZeroHomology_underlyingMap
        (φ := (sHom E Z).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0).op _) ((hg _ _).map _) _
    obtain ⟨h', h₁, h₂⟩ := P.exists_fill_restrict Z.1 ht (underlyingMap (SSet.yonedaEquiv σ).1) h hι hx
      hy fun i j => by
        refine (cycleBounding Z.1).mem_range (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0).op _ ?_
        obtain ⟨w, hw, e⟩ := CommDGAlgCat.toZeroHomology_eq_iff.1
          ((hclass j i).trans (hclass 0 i).symm)
        refine ⟨⟨w, hw⟩, Subtype.ext (e.trans ?_)⟩
        exact (map_sub ((tensorForms Z.1).map _).hom.toAlgHom _ _).symm
    let τ : (sHom E Z) _⦋m + 1⦌ := (mapsUnderFormsEquiv E.1 Z.1 (op ⦋m + 1⦌)).symm h'
    have hτ : underlyingMap τ.1 = h' :=
      (mapsUnderFormsEquiv E.1 Z.1 (op ⦋m + 1⦌)).apply_symm_apply h'
    have hface : ∀ j, boundary.ι j ≫ ∂Δ[m + 1].ι ≫ SSet.yonedaEquiv.symm τ = boundary.ι j ≫ g := by
      intro j
      apply SSet.yonedaEquiv.injective
      rw [boundary.ι_ι_assoc, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
      apply (mapsUnderFormsEquiv E.1 Z.1 (op ⦋m⦌)).injective
      show underlyingMap ((sHom E Z).map (SimplexCategory.δ j).op τ).1 = h j
      rw [underlyingMap_sHom_map, hτ]
      exact h₂ j
    refine ⟨SSet.yonedaEquiv.symm τ, boundary.hom_ext hface, SSet.yonedaEquiv.injective ?_, fun d s => ?_⟩
    · rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      apply (mapsUnderFormsEquiv R.1 Z.1 (op ⦋m + 1⦌)).injective
      exact (underlyingMap_sPrecomp ι Z _ τ).trans ((congrArg _ hτ).trans h₁)
    · obtain ⟨θ, rfl⟩ := stdSimplex.objEquiv.symm.surjective s
      refine CoherentNerve.Over.map ?_ θ.op
      refine (CoherentNerve.over_iff_vertices _ _ _).2 fun i => ?_
      obtain ⟨j, hj⟩ := exists_ne i
      obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hj.symm
      have hl : SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (j.succAbove l) =
          SimplexCategory.const ⦋0⦌ ⦋m⦌ l ≫ SimplexCategory.δ j :=
        (SimplexCategory.const_comp _ (SimplexCategory.δ j) l).symm
      rw [hl, op_comp, Functor.map_comp_apply]
      have hj' := congrArg SSet.yonedaEquiv (hface j)
      rw [boundary.ι_ι_assoc, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply] at hj'
      change CoherentNerve.Over _ _ ((sHom E Z).map _ ((sHom E Z).δ j τ))
      rw [hj']
      exact (hg _ _).map _

end SquareExtension

variable (k) in
/-- The map of the infinity-category of semifree algebras to the nerve of commutative algebras
given by `H₀`. -/
noncomputable def dgAlgebraPiZero : DGAlgebra k ⟶ nerve (CommAlgCat.{u} k) where
  app d := ↾fun S =>
    CoherentNerve.toNerveApp isConstantOnEdges_semifreeZeroHomology d.unop.len S
  naturality d d' θ := by
    ext S
    exact CoherentNerve.toNerveApp_naturality isConstantOnEdges_semifreeZeroHomology θ.unop S

/-- **Étale cells give coCartesian edges**: the edge of an extension by square cells with
invertible Jacobian is coCartesian over the nerve of commutative algebras. -/
theorem SquareExtension.isCoCartesianEdge {n : ℕ}
    {f : Fin n → MvPolynomial (Fin n) (CommDGAlgCat.zeroCycles R.1)} {ι : R.1 ⟶ E.1}
    (P : SquareExtension ι f) {t : CommDGAlgCat.zeroCycles E.1}
    (ht : t * P.jacobian - 1 ∈ CommDGAlgCat.zeroBoundaries E.1) :
    InfinityCat.IsCoCartesianEdge (dgAlgebraPiZero k)
      ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (semifreeHom ι))) :=
  CoherentNerve.isCoCartesianEdge_ofNerve_app_mk₁_of_isHomotopyCoCartesian.{u, u + 1, u} _
    isConstantOnEdges_semifreeZeroHomology _ (fun _ _ => rfl) _ (P.isHomotopyCoCartesian ht)

end DerivedGeometry
