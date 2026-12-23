import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.CoreProducts
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.FullEssential
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.RowAlgebras

/-!
# The algebras of the rows at `⟨m⟩` are tuples

Let the rows be symmetric monoidal, the one at `(0, …, 0)` with good relative tensor products,
and let them have a `Γ`-object of composite algebras.  Then in every row the algebras at `⟨j⟩`
form, up to categorical equivalence, the `j`-fold product of those at `⟨1⟩`: the maps over the
base do so, and tuples of composite algebras of the row at `(0, …, 0)` come from composite
algebras up to equivalence.

## Main results

* `HigherCat.Bridge.quasicategory_rowAlg`
* `HigherCat.Bridge.isCategoricalEquivalence_lift_rowAlgMap`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite Limits InfinityCat
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace HigherCat.Bridge

/-- Simplices with equal images under natural maps have equal restrictions. -/
theorem app_eq_of_app_eq_of_naturality {A B C : SSet.{u}} (φ : A ⟶ C) (ψ : B ⟶ C)
    {Δ Δ' : SimplexCategoryᵒᵖ} (g : Δ ⟶ Δ') {a : A.obj Δ} {b : B.obj Δ}
    (h : φ.app Δ a = ψ.app Δ b) : φ.app Δ' (A.map g a) = ψ.app Δ' (B.map g b) :=
  (NatTrans.naturality_apply φ g a).trans
    ((congrArg (C.map g) h).trans (NatTrans.naturality_apply ψ g b).symm)

/-- The full part of a product on componentwise properties is the product of the full parts. -/
theorem bijective_fullPartMap_pi {ι : Type} (A : ι → SSet.{u}) (P : ∀ i, A i _⦋0⦌ → Prop)
    (Δ : SimplexCategoryᵒᵖ) :
    Function.Bijective fun
      (x : ((∏ᶜ A).fullSubcomplex_o (fun z => ∀ i, P i ((Pi.π A i).app _ z)) : SSet.{u}).obj Δ) i =>
        (fullPartMap (Q := P i) (Pi.π A i) fun z (hz : ∀ i, P i ((Pi.π A i).app _ z)) => hz i).app
          Δ x := by
  refine ⟨fun x y h => Subtype.ext (piObj_ext fun i => congrArg Subtype.val (congrFun h i)),
    fun c => ?_⟩
  obtain ⟨z, hz⟩ : ∃ z : (∏ᶜ A).obj Δ, ∀ i, (Pi.π A i).app Δ z = (c i).1 :=
    exists_piObj (A := A) (m := Δ.unop) fun i => (c i).1
  refine ⟨⟨z, fun r i => ?_⟩, funext fun i => Subtype.ext (hz i)⟩
  show P i ((Pi.π A i).app _ ((∏ᶜ A).map _ z))
  rw [NatTrans.naturality_apply]
  exact (congrArg (fun w => P i ((A i).map _ w)) (hz i)).mpr ((c i).2 r)

variable {n m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}}
  (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal (π.app l))

/-- The algebras of a row are a full part of the maps over the base. -/
theorem rowAlg_eq_inf_fullSubcomplex (k : SegalGamma) (I : Fin n → SimplexCategory)
    (l : Fin m → SimplexCategory) :
    rowAlg π n k I l = rowHom π n k I l ⊓
      InfinityCat.fullSubcomplex _ ((rowAlg π n k I l).obj (op ⦋0⦌)) :=
  le_antisymm (fun _ _ hx => ⟨rowAlg_le_rowHom π k I l _ hx,
      fun v => Subfunctor.map _ v.op hx⟩)
    fun _ _ hx => mem_rowAlg_of_vertices hx.1 hx.2

include hπ in
/-- The algebras of a symmetric monoidal row form a quasicategory. -/
theorem quasicategory_rowAlg (k : SegalGamma) (I : Fin n → SimplexCategory)
    (l : Fin m → SimplexCategory) : Quasicategory (rowAlg π n k I l : SSet.{u}) := by
  have := innerFibration_deltaPower_proj (hπ (op l)) (n := n) k
  rw [rowAlg_eq_inf_fullSubcomplex]
  exact quasicategory_inf_fullSubcomplex _ _

/-- The property of a map over the base to be an algebra of the row. -/
abbrev IsRowAlg (π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}) (n : ℕ) (k : SegalGamma)
    (I : Fin n → SimplexCategory) (l : Fin m → SimplexCategory)
    (a : (rowHom π n k I l : SSet.{u}) _⦋0⦌) : Prop :=
  a.1 ∈ (rowAlg π n k I l).obj (op ⦋0⦌)

/-- The algebras of a row as a full part of the maps over the base. -/
noncomputable def rowAlgIso (π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}) (n : ℕ) (k : SegalGamma)
    (I : Fin n → SimplexCategory) (l : Fin m → SimplexCategory) :
    (rowAlg π n k I l : SSet.{u}) ≅
      ((rowHom π n k I l : SSet.{u}).fullSubcomplex_o (IsRowAlg π n k I l) : SSet.{u}) where
  hom := Subcomplex.lift (Subcomplex.homOfLE (rowAlg_le_rowHom π k I l)) (by
    rintro Δ _ ⟨x, rfl⟩ i
    exact Subfunctor.map _ _ x.2)
  inv := Subcomplex.lift (Subcomplex.ι _ ≫ (rowHom π n k I l).ι) (by
    rintro Δ _ ⟨x, rfl⟩
    refine mem_rowAlg_of_vertices x.1.2 fun v => ?_
    have e := x.2 (v.toOrderHom 0)
    rw [← SimplexCategory.eq_const_of_zero v] at e
    exact e)
  hom_inv_id := rfl
  inv_hom_id := rfl

variable {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)} (hY : IsAlgRows π n Y)

include hπ hY in
/-- In a row the algebras at `⟨j⟩` are the tuples of those at `⟨1⟩`. -/
theorem isCategoricalEquivalence_lift_rowAlgMap (hn : 1 ≤ n)
    (hgood : ∀ (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsDeltaOfSymmetric (π.app (op (zeroIndex m))) r → HasGoodRelativeTensorProducts r)
    (I : Fin n → SimplexCategory) (l : Fin m → SimplexCategory) (j : ℕ) :
    IsCategoricalEquivalence_o (Pi.lift fun β : Fin j =>
      rowAlgMap hY l I (SegalGamma.segalMorphism j β)) := by
  obtain ⟨u, rfl⟩ : ∃ u : Fin (n + 1) → SimplexCategory, (initFunctor n).obj u = I :=
    ⟨Fin.snoc I ⦋0⦌,
      funext fun i => Fin.snoc_castSucc (α := fun _ => SimplexCategory) ⦋0⦌ I i⟩
  let I := (initFunctor n).obj u
  let v : (SSet.stdSimplex.{u}.obj (u (Fin.last n))) _⦋0⦌ :=
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)
  let E := fun k : SegalGamma => (rowHom π n k I l : SSet.{u})
  have := innerFibration_deltaPower_proj (hπ (op l)) (n := n) (j : ℕ)
  have := innerFibration_deltaPower_proj (hπ (op l)) (n := n) (1 : ℕ)
  have : Quasicategory (∏ᶜ fun _ : Fin j => E (1 : ℕ)) :=
    quasicategory_pi (P := fun _ : Fin j => E (1 : ℕ))
  let f := fun β : Fin j => overHomMap (NDelta.overProj.{u} I)
    (deltaPowerMap (π.app (op l)) n (SegalGamma.segalMorphism j β))
    (deltaPowerMap_proj (π.app (op l)) n (SegalGamma.segalMorphism j β))
  let Q : (∏ᶜ fun _ : Fin j => E (1 : ℕ)) _⦋0⦌ → Prop :=
    fun z => ∀ β, IsRowAlg π n (1 : ℕ) I l ((Pi.π (fun _ : Fin j => E (1 : ℕ)) β).app _ z)
  have hf : ∀ β a, (Pi.π (fun _ : Fin j => E (1 : ℕ)) β).app _ ((Pi.lift f).app _ a) =
      (f β).app (op ⦋0⦌) a := fun β a => piLift_app_π _ f β a
  have hPQ : ∀ a, IsRowAlg π n (j : ℕ) I l a → Q ((Pi.lift f).app _ a) := fun a ha β => by
    show Subtype.val _ ∈ _
    rw [hf]
    exact map_mem_rowAlg hY _ ⟨a.1, ha⟩
  have hs : ∀ z, Q z → ∃ (a : E (j : ℕ) _⦋0⦌) (e : Edge ((Pi.lift f).app _ a) z),
      IsRowAlg π n (j : ℕ) I l a ∧ IsEquivalenceEdge_o e := fun z hz => by
    choose c hc using fun β => exists_compositeAlg_of_rowAlg ⟨_, hz β⟩
    obtain ⟨a₀, ha₀⟩ :=
      exists_compositeAlg_equivalent_tuple (hπ (op (zeroIndex m))) hgood hn u v c
    choose x y e hx hy using ha₀
    obtain ⟨a, ha⟩ := exists_rowAlg_degenerate (l := l) hY a₀
    let a' : E (j : ℕ) _⦋0⦌ := ⟨a.1, rowAlg_le_rowHom π _ _ _ _ a.2⟩
    let φ : (rowAlg π n (1 : ℕ) I l : SSet.{u}) ⟶ E (1 : ℕ) :=
      Subcomplex.homOfLE (rowAlg_le_rowHom π _ _ _)
    let ψ : (compositeAlg (deltaPower.proj (π.app (op (zeroIndex m))) n (1 : ℕ)) I : SSet.{u}) ⟶
        (rowAlg π n (1 : ℕ) I (zeroIndex m) : SSet.{u}) :=
      Subcomplex.homOfLE compositeAlg_le_rowAlg_zero
    have edge : ∀ β, ∃ d : Edge ((f β).app _ a')
        ((Pi.π (fun _ : Fin j => E (1 : ℕ)) β).app _ z), IsEquivalenceEdge_o d := fun β => by
      obtain ⟨s, hs⟩ := exists_rowAlg_of_image_le u
        (hY.image_rowLevel_row_le u (toZero l) (1 : ℕ))
        ((coreMap ((ihom _).map ψ)).app (op ⦋1⦌) (e β).edge) v
      let d := (Edge.mk' s).map ((core _).ι ≫ evalAt v _ ≫ φ)
      have hd : IsEquivalenceEdge_o d := isEquivalenceEdge_core_evalAt v φ (Edge.mk' s)
      have hs' : (rowIncl π n (1 : ℕ) I l).app _ d.edge.1 =
          ((ihom (NDelta.over.{u} I)).map (rowDegeneracy 𝒱 n (1 : ℕ) l)).app _
            ((rowIncl π n (1 : ℕ) I (zeroIndex m)).app _
              ((evalAt v _).app _ (e β).edge.1).1) := by
        refine hs.trans (congrArg (fun w => ((ihom (NDelta.over.{u} I)).map _).app _
          ((rowIncl π n (1 : ℕ) I (zeroIndex m)).app _ w)) ?_)
        exact congrArg Subtype.val (evalAt_app_map v ψ (e β).edge.1)
      have face : ∀ (i : Fin 2) (w : E (1 : ℕ) _⦋0⦌) (w₀ : (core ((ihom _).obj
          (compositeAlg (deltaPower.proj (π.app (op (zeroIndex m))) n (1 : ℕ)) I : SSet.{u})) :
            SSet.{u}) _⦋0⦌), SimplicialObject.δ (core _ : SSet.{u}) i (e β).edge = w₀ →
          (rowIncl π n (1 : ℕ) I l).app _ w.1 = ((ihom (NDelta.over.{u} I)).map
            (rowDegeneracy 𝒱 n (1 : ℕ) l)).app _ ((rowIncl π n (1 : ℕ) I (zeroIndex m)).app _
              ((evalAt v _).app _ w₀.1).1) →
          SimplicialObject.δ (E (1 : ℕ)) i d.edge = w := by
        rintro i w _ rfl hw
        refine Subtype.ext (rowIncl_injective π _ _ _ _ (Eq.trans ?_ hw.symm))
        exact app_eq_of_app_eq_of_naturality (rowIncl π n (1 : ℕ) I l)
          ((evalAt v _) ≫ (compositeAlg (deltaPower.proj (π.app (op (zeroIndex m))) n
            (1 : ℕ)) I).ι ≫ rowIncl π n (1 : ℕ) I (zeroIndex m) ≫
            (ihom (NDelta.over.{u} I)).map (rowDegeneracy 𝒱 n (1 : ℕ) l))
          (SimplexCategory.δ i).op hs'
      have h₁ := face 1 ((f β).app _ a') (x β) (e β).src_eq (by
        rw [hx β]
        refine (ihom_map_app_of_comm _ (deltaPowerMap_ι (π.app (op l)) n _) a.1).trans ?_
        rw [ihom_map_app_of_comm _ (deltaPowerMap_ι (π.app (op (zeroIndex m))) n _) a₀.1]
        refine (congrArg _ ha).trans (ihom_map_app_of_comm _ ?_ _).symm
        rw [← MonoidalCategory.comp_whiskerRight, ← MonoidalCategory.comp_whiskerRight]
        exact congrArg (· ▷ NDelta.{u} n)
          ((MonoidalClosed.pre (gammaUnder.{u}.map _)).naturality (𝒱.map (toZero l).op)).symm)
      have h₀ := face 0 ((Pi.π (fun _ : Fin j => E (1 : ℕ)) β).app _ z) (y β) (e β).tgt_eq
        (by rw [hy β]; exact hc β)
      exact ⟨Edge.mk d.edge h₁ h₀, isEquivalenceEdge_of_edge_eq (e := d) rfl hd⟩
    choose d hd using edge
    obtain ⟨w, hw⟩ := exists_piObj (A := fun _ : Fin j => E (1 : ℕ)) fun β => (d β).edge
    refine ⟨a', Edge.mk w ?_ ?_, a.2, isEquivalenceEdge_pi _ fun β =>
      isEquivalenceEdge_of_edge_eq (hw β).symm (hd β)⟩
    · exact piObj_ext fun β => by rw [δ_naturality_apply, hw β, hf β a']; exact (d β).src_eq
    · exact piObj_ext fun β => by rw [δ_naturality_apply, hw β]; exact (d β).tgt_eq
  have hcat := isCategoricalEquivalence_fullPartMap
    (isCategoricalEquivalence_lift_overHomMap_deltaPower (NDelta.overProj.{u} I) (hπ (op l)) j)
    hPQ hs
  have : ∀ k, Quasicategory (rowAlg π n k I l : SSet.{u}) := fun k => quasicategory_rowAlg hπ k I l
  have := SSet.quasicategory_fullSubcomplex (X := E (j : ℕ)) (IsRowAlg π n (j : ℕ) I l)
  have := SSet.quasicategory_fullSubcomplex (X := E (1 : ℕ)) (IsRowAlg π n (1 : ℕ) I l)
  have := SSet.quasicategory_fullSubcomplex (X := ∏ᶜ fun _ : Fin j => E (1 : ℕ)) Q
  have iso : ∀ {A B : SSet.{u}} (g : A ⟶ B) [IsIso g], IsCategoricalEquivalence_o g :=
    fun g _ => isCategoricalEquivalence_of_rlp (MorphismProperty.of_isIso _ g)
  refine (isCategoricalEquivalence_piLift_iff (iso (rowAlgIso π n (j : ℕ) I l).hom)
    (fun _ : Fin j => iso (rowAlgIso π n (1 : ℕ) I l).hom)
    (fun β => rowAlgMap hY l I (SegalGamma.segalMorphism j β))
    (fun β => fullPartMap (f β) fun a ha => map_mem_rowAlg hY _ ⟨a.1, ha⟩) fun β => rfl).2 ?_
  have hbij := bijective_fullPartMap_pi (fun _ : Fin j => E (1 : ℕ))
    (fun _ => IsRowAlg π n (1 : ℕ) I l)
  have := isIso_piLift_of_bijective hbij
  refine (congrArg IsCategoricalEquivalence_o (Pi.hom_ext _ _ fun β => ?_)).mp
    (hcat.comp_isIso (Pi.lift fun β => fullPartMap (Q := IsRowAlg π n (1 : ℕ) I l)
      (Pi.π (fun _ : Fin j => E (1 : ℕ)) β) fun z (hz : Q z) => hz β))
  rw [Category.assoc, Pi.lift_π, Pi.lift_π]
  refine (cancel_mono (Subcomplex.ι _)).1 ?_
  exact congrArg (Subcomplex.ι _ ≫ ·) (Pi.lift_π f β)

end HigherCat.Bridge
