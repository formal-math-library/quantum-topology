/-
The naturality cells of the unitors of the tensor product are good.
-/
import Canon.Lemmas.Bordism.MonoidalCells
import Canon.Lemmas.Bordism.SignatureClosed
import Canon.Lemmas.BordismPresentation.Signature.Model.SquareGood

/-!
# Naturality of the unitors of the tensor product

The 1-morphism of `𝟙 ⊗ f` is that of `f` with an empty summand: the inclusions of the surface
and of the bounding manifolds of `f` are bijections.  Hence the naturality squares of the two
unitors are squares between products whose middle map is the identity of `f`, and are good.

## Main results

* `isGoodCell_lNat`, `isGoodCell_rNat`: with the inverses.
-/

open CategoryTheory Bicategory
open scoped Manifold ContDiff CategoryTheory.Prod
open Set Function Topology Manifold BordismB BordismB.CSig Bordism

noncomputable section

namespace BordismPresentation.Signature

variable {B : ComponentwiseSignatureBordismBicategory}

/-- A square whose sides are `G` and `F` is good when bijections include the surface and the
bounding manifolds of `G` in those of `F`, against the maps of the products. -/
theorem isGoodCell_square_of_bijective {a a' b b' : B.toSymMonBicat.carrier} {F : a ⟶ b}
    {P : b ⟶ b'} {Q : a ⟶ a'} {G : a' ⟶ b'} (η : F ≫ P ≅ Q ≫ G)
    {Φ : (B.obj b).bounding.carrier → (B.obj b').bounding.carrier}
    (hP : (B.hom P).IsProductOver Φ)
    {Ψ : (B.obj a).bounding.carrier → (B.obj a').bounding.carrier}
    (hQ : (B.hom Q).IsProductOver Ψ)
    {s : (B.obj a').bounding.carrier → (B.obj a).bounding.carrier}
    {t : (B.obj b').bounding.carrier → (B.obj b).bounding.carrier} (hs : Surjective s)
    (ht : Surjective t) (hΨs : ∀ p, Ψ (s p) = p) (hΦt : ∀ p, Φ (t p) = p)
    (hs' : ∀ x', ∃ x, (B.obj a).bounding.outEnd x = s ((B.obj a').bounding.outEnd x'))
    (ht' : ∀ y', ∃ y, (B.obj b).bounding.outEnd y = t ((B.obj b').bounding.outEnd y'))
    {j : (B.hom G).bordism.carrier → (B.hom F).bordism.carrier} (hj : Bijective j)
    {i : (B.hom G).bounding.carrier → (B.hom F).bounding.carrier} (hic : Continuous i)
    (hi : Bijective i)
    (eS : ∀ p, (B.hom F).boundaryIncl ((B.hom F).inclBordism (j p)) =
      i ((B.hom G).boundaryIncl ((B.hom G).inclBordism p)))
    (eI : ∀ p, (B.hom F).boundaryIncl ((B.hom F).inclIn (s p)) =
      i ((B.hom G).boundaryIncl ((B.hom G).inclIn p)))
    (eO : ∀ p, (B.hom F).boundaryIncl ((B.hom F).inclOut (t p)) =
      i ((B.hom G).boundaryIncl ((B.hom G).inclOut p)))
    (cI : ∀ r x' x, (B.obj a).bounding.outEnd x = s ((B.obj a').bounding.outEnd x') →
      (B.hom F).bordism.inCollar (r, x) = j ((B.hom G).bordism.inCollar (r, x')))
    (cO : ∀ r y' y, (B.obj b).bounding.outEnd y = t ((B.obj b').bounding.outEnd y') →
      (B.hom F).bordism.outCollar (r, y) = j ((B.hom G).bordism.outCollar (r, y')))
    (Θ : B.cells.toBicategoryCells.SquareMap η.hom) (hΘ : Θ.Matches (B.hom G).bordism j id) :
    IsGoodCell η.hom ∧ IsGoodCell η.inv := by
  obtain ⟨ε, hε, hm⟩ := hΘ
  let J := Equiv.ofBijective j hj
  let I := hic.homeoOfEquivCompactToT2 (f := Equiv.ofBijective i hi)
  have hI : ∀ w, I.symm (i w) = w := fun w => I.symm_apply_apply w
  have hJ : ∀ p, J.symm (j p) = p := fun p => J.symm_apply_apply p
  refine isGoodCell_square η hP (fun p => ⟨t p, hΦt p⟩) hQ (fun p => ⟨s p, hΨs p⟩)
    (k := J.symm) ⟨⟨I.symm, I.symm.continuous, ?_, ?_, ?_⟩, ⟨i, hic, ?_, ?_, ?_⟩⟩
    J.symm.surjective ?_ ?_ Θ hε ?_
  · intro p
    obtain ⟨q, rfl⟩ := hs p
    show I.symm _ = _
    rw [eI, hI, hΨs]
  · intro p
    obtain ⟨q, rfl⟩ := hj.2 p
    show I.symm _ = _
    rw [eS, hI, hJ]
  · intro p
    obtain ⟨q, rfl⟩ := ht p
    show I.symm _ = _
    exact ((congrArg I.symm (eO q)).trans (hI _)).trans
      (congrArg (fun w => (B.hom G).boundaryIncl ((B.hom G).inclOut w)) (hΦt q).symm)
  · intro p
    obtain ⟨q, rfl⟩ := hs p
    show i _ = _
    rw [hΨs, eI]
  · intro p
    obtain ⟨q, rfl⟩ := hj.2 p
    show i _ = _
    rw [hJ, eS]
  · intro p
    obtain ⟨q, rfl⟩ := ht p
    show i _ = _
    exact (congrArg (fun w => i ((B.hom G).boundaryIncl ((B.hom G).inclOut w))) (hΦt q)).trans
      (eO q).symm
  · intro r x x' e
    obtain ⟨q, hq⟩ := hs ((B.obj a).bounding.outEnd x)
    have hqx : q = (B.obj a').bounding.outEnd x' := by
      rw [← hΨs q, hq, e]
    rw [cI r x' x (hqx ▸ hq.symm), hJ]
  · intro r y y' e
    obtain ⟨q, hq⟩ := ht ((B.obj b).bounding.outEnd y)
    have hqy : q = (B.obj b').bounding.outEnd y' := by
      rw [← hΦt q, hq, e]
    rw [cO r y' y (hqy ▸ hq.symm), hJ]
  · intro p hin hout
    obtain ⟨q, rfl⟩ := hj.2 p
    rw [hJ]
    refine hm q (fun h => hin ?_) (fun h => hout ?_)
    · obtain ⟨⟨r, x'⟩, hr, rfl⟩ := h
      obtain ⟨x, hx⟩ := hs' x'
      exact ⟨(r, x), hr, cI r x' x hx⟩
    · obtain ⟨⟨r, y'⟩, hr, rfl⟩ := h
      obtain ⟨y, hy⟩ := ht' y'
      exact ⟨(r, y), hr, cO r y' y hy⟩

/-- The bounding surface of the unit and both manifolds of its identity have no point. -/
theorem isEmpty_unit_pieces (B : ComponentwiseSignatureBordismBicategory) :
    IsEmpty (B.obj B.toSymMonBicat.monoidal.tensorUnit.unit).bounding.carrier ∧
      IsEmpty (B.hom (𝟙 B.toSymMonBicat.monoidal.tensorUnit.unit)).bordism.carrier ∧
      IsEmpty (B.hom (𝟙 B.toSymMonBicat.monoidal.tensorUnit.unit)).bounding.carrier := by
  have h : IsEmpty (B.obj B.toSymMonBicat.monoidal.tensorUnit.unit).manifold.carrier :=
    B.cells.obj_unit ▸ (inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 1).carrier))
  have h' := (B.obj B.toSymMonBicat.monoidal.tensorUnit.unit).isEmpty_bounding
  obtain ⟨-, c, e, -⟩ := B.bicategoryCells.hom_id B.toSymMonBicat.monoidal.tensorUnit.unit
  exact ⟨h', ⟨fun p => h.false (c.symm p).2⟩, ⟨fun p => h'.false (e.symm p).2⟩⟩

/-- The naturality 2-cells of the left unitor of the tensor product are good, with their
inverses. -/
theorem isGoodCell_lNat {a a' : B.toSymMonBicat.carrier} (f : a ⟶ a') :
    IsGoodCell (B.toSymMonBicat.monoidal.tensorUnit.lNat f).hom ∧
      IsGoodCell (B.toSymMonBicat.monoidal.tensorUnit.lNat f).inv := by
  let u := B.toSymMonBicat.monoidal.tensorUnit.unit
  obtain ⟨Θ, hΘ⟩ := B.cells.leftUnitorNat f
  obtain ⟨⟨Φ, hΦ, hP⟩, -⟩ := B.productCells.2.1 a'
  obtain ⟨⟨Ψ, hΨ, hQ⟩, -⟩ := B.productCells.2.1 a
  obtain ⟨⟨hs, ht⟩, hS, hb, -, eS, -, eI, -, eO, ⟨-, cI⟩, -, cO⟩ := B.isTensorUnion.1 (𝟙 u) f
  obtain ⟨e₀, eu, eu'⟩ := isEmpty_unit_pieces B
  have hcover : ∀ {X Y Z : Type} [IsEmpty X] {i₁ : X → Z} {i₂ : Y → Z},
      IsCompl (range i₁) (range i₂) → Surjective i₂ := fun h z => by
    rcases h.sup_eq_top.ge (mem_univ z) with ⟨x, rfl⟩ | hz
    · exact isEmptyElim x
    · exact hz
  obtain ⟨-, ι₁, ι₂, -, -, -, hι⟩ := B.obj_tensor u a
  obtain ⟨-, ι₁', ι₂', -, -, -, hι'⟩ := B.obj_tensor u a'
  exact isGoodCell_square_of_bijective (B.toSymMonBicat.monoidal.tensorUnit.lNat f) hP hQ
    (s := B.boundSumInr u a) (t := B.boundSumInr u a') (hcover hs.2.1) (hcover ht.2.1) hΨ hΦ
    (fun x => ⟨ι₂ x, hι _ x⟩) (fun y => ⟨ι₂' y, hι' _ y⟩) (j := B.cells.sumInr (𝟙 u) f)
    ⟨hS.1.2, hcover hS.2.1⟩ (i := B.boundTensorInr (𝟙 u) f)
    hb.2.2.2.1.contMDiff.continuous ⟨hb.1.2, hcover hb.2.1⟩
    (eS _) (eI _) (eO _) cI cO Θ hΘ

/-- The naturality 2-cells of the right unitor of the tensor product are good, with their
inverses. -/
theorem isGoodCell_rNat {a a' : B.toSymMonBicat.carrier} (f : a ⟶ a') :
    IsGoodCell (B.toSymMonBicat.monoidal.tensorUnit.rNat f).hom ∧
      IsGoodCell (B.toSymMonBicat.monoidal.tensorUnit.rNat f).inv := by
  let u := B.toSymMonBicat.monoidal.tensorUnit.unit
  obtain ⟨Θ, hΘ⟩ := B.cells.rightUnitorNat f
  obtain ⟨⟨Φ, hΦ, hP⟩, -⟩ := B.productCells.2.2.1 a'
  obtain ⟨⟨Ψ, hΨ, hQ⟩, -⟩ := B.productCells.2.2.1 a
  obtain ⟨⟨hs, ht⟩, hS, hb, eS, -, eI, -, eO, -, ⟨cI, -⟩, cO, -⟩ := B.isTensorUnion.1 f (𝟙 u)
  obtain ⟨e₀, eu, eu'⟩ := isEmpty_unit_pieces B
  have hcover : ∀ {X Y Z : Type} [IsEmpty Y] {i₁ : X → Z} {i₂ : Y → Z},
      IsCompl (range i₁) (range i₂) → Surjective i₁ := fun h z => by
    rcases h.sup_eq_top.ge (mem_univ z) with hz | ⟨y, rfl⟩
    · exact hz
    · exact isEmptyElim y
  obtain ⟨-, ι₁, ι₂, -, -, hι, -⟩ := B.obj_tensor a u
  obtain ⟨-, ι₁', ι₂', -, -, hι', -⟩ := B.obj_tensor a' u
  exact isGoodCell_square_of_bijective (B.toSymMonBicat.monoidal.tensorUnit.rNat f) hP hQ
    (s := B.boundSumInl a u) (t := B.boundSumInl a' u) (hcover hs.2.1) (hcover ht.2.1) hΨ hΦ
    (fun x => ⟨ι₁ x, hι _ x⟩) (fun y => ⟨ι₁' y, hι' _ y⟩) (j := B.cells.sumInl f (𝟙 u))
    ⟨hS.1.1, hcover hS.2.1⟩ (i := B.boundTensorInl f (𝟙 u))
    hb.2.2.1.1.contMDiff.continuous ⟨hb.1.1, hcover hb.2.1⟩
    (eS _) (eI _) (eO _) cI cO Θ hΘ

end BordismPresentation.Signature

end
