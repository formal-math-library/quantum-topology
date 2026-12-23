import Canon.AlgebraicTopology.SimplicialSet.Bisimplicial

universe u

open CategoryTheory Limits MonoidalCategory Simplicial Opposite
open scoped MonoidalCategory.ExternalProduct

namespace BisSet

/-- Yoneda for `Δ^m ⊠ Δ^n`: maps `Δ^m ⊠ Δ^n → X` are the `(m, n)`-simplices of `X`. -/
def boxYoneda (X : BisSet.{u}) (m n : ℕ) : (Δ[m] ⊠ Δ[n] ⟶ X) ≃ X.obj (op ⦋m⦌, op ⦋n⦌) where
  toFun g := g.app (op ⦋m⦌, op ⦋n⦌)
    (SSet.stdSimplex.objEquiv.symm (𝟙 _), SSet.stdSimplex.objEquiv.symm (𝟙 _))
  invFun x :=
    { app := fun p => ↾fun s => X.map (X := (op ⦋m⦌, op ⦋n⦌)) (Y := p)
        ((SSet.stdSimplex.objEquiv s.1).op, (SSet.stdSimplex.objEquiv s.2).op) x
      naturality := fun p q f => by
        ext s
        simp only [TypeCat.Fun.toFun_apply, ConcreteCategory.comp_apply, TypeCat.ofHom_apply]
        exact X.map_comp_apply (X := (op ⦋m⦌, op ⦋n⦌)) (Y := p) (Z := q)
          ((SSet.stdSimplex.objEquiv s.1).op, (SSet.stdSimplex.objEquiv s.2).op) f x }
  left_inv g := by
    ext p s
    simp only [TypeCat.Fun.toFun_apply, TypeCat.ofHom_apply]
    have e : (Δ[m] ⊠ Δ[n]).map (X := (op ⦋m⦌, op ⦋n⦌)) (Y := p)
        ((SSet.stdSimplex.objEquiv s.1).op, (SSet.stdSimplex.objEquiv s.2).op)
        ((SSet.stdSimplex.objEquiv.symm (𝟙 ⦋m⦌), SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)) :
          Δ[m] _⦋m⦌ × Δ[n] _⦋n⦌) = s := by
      first
        | rfl
        | (change (SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv s.1 ≫ 𝟙 _),
              SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv s.2 ≫ 𝟙 _)) = s
           simp)
    exact (NatTrans.naturality_apply g (X := (op ⦋m⦌, op ⦋n⦌)) (Y := p)
      ((SSet.stdSimplex.objEquiv s.1).op, (SSet.stdSimplex.objEquiv s.2).op)
      ((SSet.stdSimplex.objEquiv.symm (𝟙 ⦋m⦌), SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)) :
          Δ[m] _⦋m⦌ × Δ[n] _⦋n⦌)).symm.trans
      (congrArg (fun y : (Δ[m] ⊠ Δ[n]).obj p => g.app p y) e)
  right_inv x := by
    simp only [TypeCat.ofHom_apply, Equiv.apply_symm_apply, op_id]
    exact X.map_id_apply (op ⦋m⦌, op ⦋n⦌) x

/-- The empty bisimplicial set. -/
def empty : BisSet.{u} := (Functor.const _).obj PEmpty

/-- The map from the empty bisimplicial set. -/
def emptyTo (Y : BisSet.{u}) : empty ⟶ Y where
  app _ := ↾fun x => PEmpty.elim x
  naturality _ _ _ := by ext x; exact PEmpty.elim x

/-- `∂Δ^0 ⊠ Δ^0 ∪ Δ^0 ⊠ ∂Δ^0` is empty. -/
theorem boxUnion_boundary_zero_false (p : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ)
    (x : (boxUnion.{u} ∂Δ[0] ∂Δ[0]).toFunctor.obj p) : False := by
  obtain ⟨x, hx⟩ := x
  simp [boxUnion, SSet.boundary_zero] at hx

/-- Changing the admissible horn indices to a weaker condition enlarges the bi-horns. -/
theorem biHorns_mono {adm adm' : (n : ℕ) → Fin (n + 2) → Prop}
    (h : ∀ n k, adm n k → adm' n k) : biHorns.{u} adm ≤ biHorns.{u} adm' := by
  intro _ _ f hf
  cases hf with
  | fst m n k hk => exact .fst m n k (h _ _ hk)
  | snd m n k hk => exact .snd m n k (h _ _ hk)

/-- The embedding of simplicial sets as constant simplicial spaces is fully faithful.
Catalogue: ht-def-simplicial-space. -/
theorem const_full_faithful : (const.{u}).Full ∧ (const.{u}).Faithful := by
  refine ⟨⟨fun {K L} f => ⟨
    { app := fun n => f.app (op ⦋0⦌, n)
      naturality := fun a b g =>
        f.naturality (X := (op ⦋0⦌, a)) (Y := (op ⦋0⦌, b)) (𝟙 _, g) }, ?_⟩⟩,
    ⟨fun {K L} α β h => NatTrans.ext (funext fun n => congr_app h (op ⦋0⦌, n))⟩⟩
  refine NatTrans.ext (funext fun q => ?_)
  obtain ⟨p, n⟩ := q
  have h := f.naturality (X := (op ⦋0⦌, n)) (Y := (p, n))
    ((SimplexCategory.isTerminalZero.from p.unop).op, 𝟙 n)
  change K.map (𝟙 n) ≫ (f.app (p, n) : K.obj n ⟶ L.obj n) =
    (f.app (op ⦋0⦌, n) : K.obj n ⟶ L.obj n) ≫ L.map (𝟙 n) at h
  exact ((Category.comp_id (f.app (op ⦋0⦌, n) : K.obj n ⟶ L.obj n)).symm.trans
    ((congrArg (fun g => (f.app (op ⦋0⦌, n) : K.obj n ⟶ L.obj n) ≫ g)
      (L.map_id n)).symm.trans h.symm)).trans
    ((congrArg (fun g => g ≫ (f.app (p, n) : K.obj n ⟶ L.obj n)) (K.map_id n)).trans
      (Category.id_comp (f.app (p, n) : K.obj n ⟶ L.obj n)))

/-- In a constant simplicial space the simplicial-direction structure maps are identities.
Catalogue: ht-def-simplicial-space. -/
theorem const_map_simplicial (K : SSet.{u}) {m m' : SimplexCategoryᵒᵖ} (g : m ⟶ m')
    (n : SimplexCategoryᵒᵖ) : (const.obj K).map (X := (m, n)) (Y := (m', n)) (g, 𝟙 n) = 𝟙 _ :=
  K.map_id n

/-- The diagonal of the constant simplicial space on `K` is `K`.
Catalogue: ht-def-diagonal-of-a-bisimplicial-set. -/
theorem diagonal_const (K : SSet.{u}) : diagonal.obj (const.obj K) = K := rfl

/-- `δ_!` is left adjoint to the diagonal.
Catalogue: ht-def-diagonal-of-a-bisimplicial-set. -/
theorem diagonalLeft_adjunction : Nonempty (diagonalLeft.{u} ⊣ diagonal.{u}) :=
  ⟨Functor.lanAdjunction _ _⟩

/-- `δ_*` is right adjoint to the diagonal.
Catalogue: ht-def-diagonal-of-a-bisimplicial-set. -/
theorem diagonalRight_adjunction : Nonempty (diagonal.{u} ⊣ diagonalRight.{u}) :=
  ⟨Functor.ranAdjunction _ _⟩

/-- `(X^{Δ^n})_m ≅ X_{m,n}`.
Catalogue: ht-con-cotensors-of-a-bisimplicial-set-by-a-simplicial-set. -/
theorem cotensor_stdSimplex (X : BisSet.{u}) (m n : ℕ) :
    Nonempty ((cotensor X Δ[n]).obj (op ⦋m⦌) ≃ X.obj (op ⦋m⦌, op ⦋n⦌)) :=
  ⟨boxYoneda X m n⟩

/-- `(^{Δ^m} X)_n ≅ X_{m,n}`.
Catalogue: ht-con-cotensors-of-a-bisimplicial-set-by-a-simplicial-set. -/
theorem cotensorLeft_stdSimplex (X : BisSet.{u}) (m n : ℕ) :
    Nonempty ((cotensorLeft Δ[m] X).obj (op ⦋n⦌) ≃ X.obj (op ⦋m⦌, op ⦋n⦌)) :=
  ⟨boxYoneda X m n⟩

/-- `δ_{A,B,!} ⊣ δ*^{A,B}`.
Catalogue: ht-con-adjunction-between-simplicial-sets-over-a-product-and-bisimp. -/
theorem overDiagonalLeft_adjunction (A B : SSet.{u}) :
    Nonempty (overDiagonalLeft A B ⊣ overDiagonal A B) :=
  ⟨(Over.mapIso (diagonalBoxIso A B)).symm.toAdjunction.comp
    (Over.postAdjunctionRight ((Functor.diag SimplexCategoryᵒᵖ).lanAdjunction (Type u)))⟩

/-- `δ*^{A,B} ⊣ δ_{A,B,*}`.
Catalogue: ht-con-adjunction-between-simplicial-sets-over-a-product-and-bisimp. -/
theorem overDiagonalRight_adjunction (A B : SSet.{u}) :
    Nonempty (overDiagonal A B ⊣ overDiagonalRight A B) :=
  ⟨(Over.postAdjunctionLeft ((Functor.diag SimplexCategoryᵒᵖ).ranAdjunction (Type u))).comp
    (Over.mapIso (diagonalBoxIso A B)).toAdjunction⟩

/-- `δ*^{A,B}` sends the terminal object `A ⊠ B` to an isomorphism onto `A × B`.
Catalogue: ht-con-adjunction-between-simplicial-sets-over-a-product-and-bisimp. -/
theorem overDiagonal_terminal (A B : SSet.{u}) :
    IsIso ((overDiagonal A B).obj (Over.mk (𝟙 (A ⊠ B)))).hom := by
  change IsIso (diagonal.map (𝟙 (A ⊠ B)) ≫ (diagonalBoxIso A B).hom)
  infer_instance

/-- The outer bi-horn `Δ^1 ⊠ ∂Δ^0 ∪ Λ^1_0 ⊠ Δ^0 → Δ^1 ⊠ Δ^0` is bi-anodyne.
Catalogue: ht-def-bi-anodyne-extension. -/
theorem biAnodyne_fst_outer : biAnodyne.{u} (boxUnion Λ[1, 0] ∂Δ[0]).ι :=
  (MorphismProperty.sInf_iff _ _).2 fun _ hW => hW.1 _ (biHorns.fst 0 0 0 trivial)

/-- The second-variable bi-horn `Δ^0 ⊠ Λ^1_0 ∪ ∂Δ^0 ⊠ Δ^1 → Δ^0 ⊠ Δ^1` is bi-anodyne.
Catalogue: ht-def-bi-anodyne-extension. -/
theorem biAnodyne_snd_outer : biAnodyne.{u} (boxUnion ∂Δ[0] Λ[1, 0]).ι :=
  (MorphismProperty.sInf_iff _ _).2 fun _ hW => hW.1 _ (biHorns.snd 0 0 0 trivial)

/-- The bi-horn with `Λ^1_0` (`k = 0 < m = 1`) is left bi-anodyne.
Catalogue: ht-def-left-bi-anodyne-extension. -/
theorem leftBiAnodyne_fst_zero : leftBiAnodyne.{u} (boxUnion Λ[1, 0] ∂Δ[0]).ι :=
  (MorphismProperty.sInf_iff _ _).2 fun _ hW => hW.1 _ (biHorns.fst 0 0 0 (by decide))

/-- Every left bi-anodyne extension is bi-anodyne.
Catalogue: ht-def-left-bi-anodyne-extension. -/
theorem leftBiAnodyne_le_biAnodyne : leftBiAnodyne.{u} ≤ biAnodyne.{u} :=
  sInf_le_sInf fun _ hW => ⟨le_trans (biHorns_mono fun _ _ _ => trivial) hW.1, hW.2⟩

/-- The bi-horn with `Λ^1_1` (`0 < k = m = 1`) is right bi-anodyne.
Catalogue: ht-def-right-bi-anodyne-extension. -/
theorem rightBiAnodyne_fst_last : rightBiAnodyne.{u} (boxUnion Λ[1, 1] ∂Δ[0]).ι :=
  (MorphismProperty.sInf_iff _ _).2 fun _ hW => hW.1 _ (biHorns.fst 0 0 1 (by decide))

/-- Every right bi-anodyne extension is bi-anodyne.
Catalogue: ht-def-right-bi-anodyne-extension. -/
theorem rightBiAnodyne_le_biAnodyne : rightBiAnodyne.{u} ≤ biAnodyne.{u} :=
  sInf_le_sInf fun _ hW => ⟨le_trans (biHorns_mono fun _ _ _ => trivial) hW.1, hW.2⟩

/-- Isomorphisms are Kan bifibrations.
Catalogue: ht-def-kan-bifibration. -/
theorem kanBifibrations_of_isIso {X Y : BisSet.{u}} (f : X ⟶ Y) [IsIso f] :
    kanBifibrations f :=
  fun _ _ _ _ => inferInstance

/-- Every Kan bifibration is a left bifibration.
Catalogue: ht-def-left-bifibration. -/
theorem kanBifibrations_le_left : kanBifibrations.{u} ≤ leftBifibrations.{u} :=
  fun _ _ _ hf _ _ i hi => hf i (leftBiAnodyne_le_biAnodyne i hi)

/-- Every Kan bifibration is a right bifibration.
Catalogue: ht-def-right-bifibration. -/
theorem kanBifibrations_le_right : kanBifibrations.{u} ≤ rightBifibrations.{u} :=
  fun _ _ _ hf _ _ i hi => hf i (rightBiAnodyne_le_biAnodyne i hi)

/-- Isomorphisms are left bifibrations.
Catalogue: ht-def-left-bifibration. -/
theorem leftBifibrations_of_isIso {X Y : BisSet.{u}} (f : X ⟶ Y) [IsIso f] :
    leftBifibrations f :=
  fun _ _ _ _ => inferInstance

/-- Isomorphisms are right bifibrations.
Catalogue: ht-def-right-bifibration. -/
theorem rightBifibrations_of_isIso {X Y : BisSet.{u}} (f : X ⟶ Y) [IsIso f] :
    rightBifibrations f :=
  fun _ _ _ _ => inferInstance

/-- The terminal bisimplicial set is a Kan bicomplex.
Catalogue: ht-def-kan-bicomplex. -/
theorem isKanBicomplex_terminal : IsKanBicomplex (⊤_ BisSet.{u}) := by
  have : IsIso (terminal.from (⊤_ BisSet.{u})) :=
    ⟨⟨𝟙 _, terminal.hom_ext _ _, terminal.hom_ext _ _⟩⟩
  exact kanBifibrations_of_isIso _

/-- A Kan bicomplex is left bifibrant: `X → ∗` is a left bifibration.
Catalogue: ht-def-kan-bicomplex. -/
theorem IsKanBicomplex.leftBifibrant {X : BisSet.{u}} (hX : IsKanBicomplex X) :
    leftBifibrations (terminal.from X) :=
  kanBifibrations_le_left _ hX

/-- Every Kan bifibration is a naive fibration.
Catalogue: ht-con-model-category-structure-on-bisimplicial-sets-from-the-inter. -/
theorem kanBifibrations_le_naiveFibrations : kanBifibrations.{u} ≤ naiveFibrations.{u} :=
  fun _ _ _ hf m n k => hf _
    ((MorphismProperty.sInf_iff _ _).2 fun _ hW => hW.1 _ (biHorns.snd m n k trivial))

/-- `∅ → Δ^0 ⊠ Δ^0` is not a trivial fibration.
Catalogue: ht-con-model-category-structure-on-bisimplicial-sets-from-the-inter. -/
theorem not_trivialFibrations_emptyTo : ¬ trivialFibrations.{u} (emptyTo (Δ[0] ⊠ Δ[0])) := by
  intro h
  have sq : CommSq
      ({ app := fun p => ↾fun x => (boxUnion_boundary_zero_false p x).elim
         naturality := fun p _ _ => by ext x; exact (boxUnion_boundary_zero_false p x).elim } :
        (boxUnion ∂Δ[0] ∂Δ[0]).toFunctor ⟶ empty)
      (boxUnion ∂Δ[0] ∂Δ[0]).ι (emptyTo _) (𝟙 _) :=
    ⟨by ext p x; exact (boxUnion_boundary_zero_false p x).elim⟩
  have := (h 0 0).sq_hasLift sq
  exact PEmpty.elim (sq.lift.app (op ⦋0⦌, op ⦋0⦌)
    (SSet.stdSimplex.objEquiv.symm (𝟙 _), SSet.stdSimplex.objEquiv.symm (𝟙 _)))

end BisSet
