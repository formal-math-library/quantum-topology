/-
Colimits over products of weakly contractible shapes in symmetric monoidal quasicategories.
-/
import Canon.Bridge.Proofs.InfinityCat.GoodBridge.Straightened
import Canon.Bridge.Proofs.InfinityCat.SiftedColimits
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.IteratedColimit

/-!
# Colimits over products of shapes

Let a symmetric monoidal infinity-category be compatible with colimits of small shapes.  A diagram
on a product of small shapes, over each of which constant cylinders are colimits, whose `j`-th
coordinate only depends on the `j`-th variable has its colimits kept by all maps of finite pointed
sets: the tensor product of colimits is the colimit of the tensor products, one variable after the
other.  In contrast to the case of a sifted shape no diagonal is used.

See more: Lurie, *Higher algebra*, the proof of Proposition 3.1.3.3.

## Main definitions

* `SSet.piShape`: a product of finitely many simplicial sets, dimensionwise.

## Main results

* `InfinityCat.Rectification.preservesColimitOf_straighten_map_piShape`
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift lift_fst lift_snd)

noncomputable section

namespace SSet

/-- The product of a finite sequence of simplicial sets, taken dimensionwise. -/
abbrev piShape {m : ℕ} (K : Fin m → SSet.{u}) : SSet.{u} where
  obj d := ∀ j, (K j).obj d
  map g := ↾fun (x : ∀ j, (K j).obj _) j ↦ (K j).map g (x j)
  map_id d := ConcreteCategory.hom_ext _ _ fun x ↦ funext fun j ↦ by
    exact (K j).map_id_apply _ (x j)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun x ↦ funext fun j ↦ by
    exact (K j).map_comp_apply f g (x j)

/-- The projections of a product of simplicial sets. -/
def piShape.proj {m : ℕ} (K : Fin m → SSet.{u}) (j : Fin m) : piShape K ⟶ K j where
  app d := ↾fun (x : ∀ j, (K j).obj d) ↦ x j
  naturality _ _ _ := rfl

/-- A product of a sequence is the product of its beginning with its last member. -/
def piShape.succIso {m : ℕ} (K : Fin (m + 1) → SSet.{u}) :
    piShape (fun j ↦ K (Fin.castSucc j)) ⊗ K (Fin.last m) ≅ piShape K :=
  NatIso.ofComponents
    (fun d ↦
      { hom := ↾fun (x : (∀ j : Fin m, (K (Fin.castSucc j)).obj d) × (K (Fin.last m)).obj d) ↦
          ((fun j ↦ Fin.lastCases (motive := fun j ↦ (K j).obj d) x.2 x.1 j) : ∀ j, (K j).obj d)
        inv := ↾fun (x : ∀ j, (K j).obj d) ↦
          ((fun j ↦ x (Fin.castSucc j), x (Fin.last m)) :
            (∀ j : Fin m, (K (Fin.castSucc j)).obj d) × (K (Fin.last m)).obj d)
        hom_inv_id := ConcreteCategory.hom_ext _ _ fun x ↦ by
          obtain ⟨a, b⟩ := x
          refine Prod.ext (funext fun (j : Fin m) ↦ ?_) ?_
          · exact Fin.lastCases_castSucc (motive := fun j ↦ (K j).obj d)
              (last := b) (cast := a) j
          · exact Fin.lastCases_last (motive := fun j ↦ (K j).obj d) (last := b) (cast := a)
        inv_hom_id := ConcreteCategory.hom_ext _ _ fun x ↦ by
          refine funext fun (j : Fin (m + 1)) ↦ ?_
          refine Fin.lastCases ?_ (fun i ↦ ?_) j
          · exact Fin.lastCases_last (motive := fun j ↦ (K j).obj d)
          · exact Fin.lastCases_castSucc (motive := fun j ↦ (K j).obj d) i })
    fun {d e} g ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
      refine funext fun (j : Fin (m + 1)) ↦ ?_
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · exact (Fin.lastCases_last (motive := fun j ↦ (K j).obj e)).trans
          (congrArg ((K (Fin.last m)).map g)
            (Fin.lastCases_last (motive := fun j ↦ (K j).obj d)).symm)
      · exact (Fin.lastCases_castSucc (motive := fun j ↦ (K j).obj e) i).trans
          (congrArg ((K (Fin.castSucc i)).map g)
            (Fin.lastCases_castSucc (motive := fun j ↦ (K j).obj d) i).symm)

/-- The last projection of a product through its decomposition. -/
theorem piShape.succIso_hom_proj_last {m : ℕ} (K : Fin (m + 1) → SSet.{u}) :
    (succIso K).hom ≫ proj K (Fin.last m) = snd _ _ :=
  SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun ⟨a, b⟩ ↦
    Fin.lastCases_last (motive := fun j ↦ (K j).obj d) (last := b) (cast := a)

/-- The other projections of a product through its decomposition. -/
theorem piShape.succIso_hom_proj_castSucc {m : ℕ} (K : Fin (m + 1) → SSet.{u}) (i : Fin m) :
    (succIso K).hom ≫ proj K (Fin.castSucc i) = fst _ _ ≫ proj _ i :=
  SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun ⟨a, b⟩ ↦
    Fin.lastCases_castSucc (motive := fun j ↦ (K j).obj d) (last := b) (cast := a) i

/-- A product of small simplicial sets is small. -/
theorem small_piShape {m : ℕ} (K : Fin m → SSet.{u + 1}) [∀ j d, Small.{u} ((K j).obj d)]
    (d : SimplexCategoryᵒᵖ) : Small.{u} ((piShape K).obj d) :=
  inferInstanceAs (Small.{u} (∀ j, (K j).obj d))

/-- Constant cylinders are colimits over a product with that property in both factors. -/
theorem isColimitCylinder_const_prod {K L X : SSet.{u}} [Quasicategory X]
    (hK : ∀ x : X _⦋0⦌, IsColimitCylinder (const x : K ⊗ Δ[1] ⟶ X) x)
    (hL : ∀ x : X _⦋0⦌, IsColimitCylinder (const x : L ⊗ Δ[1] ⟶ X) x) (x : X _⦋0⦌) :
    IsColimitCylinder (const x : (K ⊗ L) ⊗ Δ[1] ⟶ X) x := by
  have h := (hK x).fst_whiskerRight hL
  rwa [comp_const] at h

/-- Constant cylinders are colimits over a product of shapes with that property. -/
theorem isColimitCylinder_const_piShape : ∀ {m : ℕ} (K : Fin m → SSet.{u})
    (_ : ∀ j (X : SSet.{u}) [Quasicategory X] (x : X _⦋0⦌),
      IsColimitCylinder (const x : K j ⊗ Δ[1] ⟶ X) x)
    (X : SSet.{u}) [Quasicategory X] (x : X _⦋0⦌),
      IsColimitCylinder (const x : piShape K ⊗ Δ[1] ⟶ X) x := by
  intro m
  induction m with
  | zero =>
    intro K _ X _ x
    let e : piShape K ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _
    have : IsIso e := by
      have : ∀ d : SimplexCategoryᵒᵖ, IsIso (e.app d) := fun d ↦ (isIso_iff_bijective _).2
        ⟨fun (a b : ∀ j, (K j).obj d) _ ↦ funext fun j : Fin 0 ↦ j.elim0,
          fun _ ↦ ⟨fun j : Fin 0 ↦ j.elim0, eq_of_stdSimplex_zero _ _⟩⟩
      exact NatIso.isIso_of_isIso_app _
    let H : Homotopy (const x : (Δ[0] : SSet.{u}) ⟶ X) (const x) :=
      Homotopy.ofCylinder (const x) (comp_const _ _) (comp_const _ _)
    have hpt : IsColimitCylinder (const x : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ X) x :=
      ⟨const x, H, rfl, isColimitCocone_ofHomotopy_of_isTerminal stdSimplex.isTerminalObj₀ H
        (stdSimplex.objEquiv.symm (𝟙 _)) (isEquivalenceEdge_of_edge_eq (e := Edge.id x)
          (congrArg (fun a => X.map (Quiver.Hom.op a) x) (Subsingleton.elim _ _))
          ⟨{ inv := Edge.id x, homInvId := Edge.CompStruct.idComp _,
             invHomId := Edge.CompStruct.idComp _ }⟩)⟩
    have h := (IsColimitCylinder.precomp_iff_rightAnodyne (k := const x) (comp_const _ _) e
      (rightAnodyne.of_isIso _)).2 hpt
    rwa [comp_const] at h
  | succ m ih =>
    intro K hK X _ x
    have h := isColimitCylinder_const_prod (fun x ↦ ih (fun j ↦ K (Fin.castSucc j)) (fun j ↦ hK _) X x)
      (fun x ↦ hK (Fin.last m) X x) x
    have h' := (IsColimitCylinder.precomp_iff_rightAnodyne (k := const x) (comp_const _ _)
      (piShape.succIso K).inv (rightAnodyne.of_isIso _)).2 h
    rwa [comp_const] at h'

/-- Preservation of the colimits of a diagram passes to its composite with the projection from a
product with a shape over which constant cylinders are colimits. -/
theorem PreservesColimitOf.fst_comp {K L X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y]
    (hLX : ∀ x : X _⦋0⦌, IsColimitCylinder (const x : L ⊗ Δ[1] ⟶ X) x)
    (hLY : ∀ y : Y _⦋0⦌, IsColimitCylinder (const y : L ⊗ Δ[1] ⟶ Y) y)
    {g : X ⟶ Y} {d : K ⟶ X} (hd : ∃ k z, ι₀ ≫ k = d ∧ IsColimitCylinder k z)
    (hg : PreservesColimitOf g d) : PreservesColimitOf g (fst K L ≫ d) := by
  obtain ⟨k, z, hk₀, hk⟩ := hd
  refine PreservesColimitOf.of_isColimitCylinder (k := fst K L ▷ Δ[1] ≫ k)
    (by rw [ι₀_comp_assoc, hk₀]) (hk.fst_whiskerRight hLX) ?_
  rw [Category.assoc]
  exact (hg k z hk₀ hk).fst_whiskerRight hLY

end SSet

namespace InfinityCat

open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

variable {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}

/-- The tensor product keeps the colimit of a diagram on a product whose first coordinate only
depends on the first variable and whose second on the second. -/
theorem preservesColimitOf_fold_prod (hsm : IsSymmetricMonoidal q) {K L : SSet.{u + 1}}
    (hK : IsCompatibleWithColimitsOfShape K (𝟙 _) q)
    (hL : IsCompatibleWithColimitsOfShape L (𝟙 _) q)
    (hKc : ∀ (X : SSet.{u + 1}) [Quasicategory X] (x : X _⦋0⦌),
      IsColimitCylinder (const x : K ⊗ Δ[1] ⟶ X) x)
    (hLc : ∀ (X : SSet.{u + 1}) [Quasicategory X] (x : X _⦋0⦌),
      IsColimitCylinder (const x : L ⊗ Δ[1] ⟶ X) x)
    {F : Fin 2 → ((fibre q (NFin.pt 2) : SSet.{u + 1}) ⟶ fibre q (NFin.pt 1))}
    (hF : ∀ i, IsAssociatedFunctor q (NFin.rho 2 i) (F i))
    (hFe : IsCategoricalEquivalence_o (Pi.lift F))
    {T : (fibre q (NFin.pt 2) : SSet.{u + 1}) ⟶ fibre q (NFin.pt 1)}
    (hT : IsAssociatedFunctor q (NFin.fold 2) T)
    {G : (∏ᶜ fun _ : Fin 2 => (fibre q (NFin.pt 1) : SSet.{u + 1})) ⟶ fibre q (NFin.pt 2)}
    (hG : AreNaturallyEquivalent (G ≫ Pi.lift F) (𝟙 _))
    (a : K ⟶ (fibre q (NFin.pt 1) : SSet.{u + 1})) (b : L ⟶ (fibre q (NFin.pt 1) : SSet.{u + 1}))
    {d : K ⊗ L ⟶ (fibre q (NFin.pt 2) : SSet.{u + 1})}
    (h₀ : AreEquivalentMaps (d ≫ F 0) (fst K L ≫ a))
    (h₁ : AreEquivalentMaps (d ≫ F 1) (snd K L ≫ b)) :
    PreservesColimitOf T d := by
  have := hsm.isCoCartesianFibration.1
  have : ∀ m, Quasicategory (fibre q (NFin.pt m) : SSet.{u + 1}) := fun _ => quasicategory_fibre q _
  obtain ⟨ka, za, hka, hca⟩ := hK.1 (NFin.pt 1) rfl a
  obtain ⟨kb, zb, hkb, hcb⟩ := hL.1 (NFin.pt 1) rfl b
  have hka' := isColimitCocone_iff_isColimitCylinder.1 hca
  have hkb' := isColimitCocone_iff_isColimitCylinder.1 hcb
  let P : (fibre q (NFin.pt 1) : SSet.{u + 1}) ⊗ fibre q (NFin.pt 1) ⟶
      fibre q (NFin.pt 2) := Pi.lift ![fst _ _, snd _ _] ≫ G
  have hP : ∀ {M : SSet.{u + 1}} (X : M ⟶
      (fibre q (NFin.pt 1) : SSet.{u + 1}) ⊗ fibre q (NFin.pt 1)) (i : Fin 2),
      AreNaturallyEquivalent ((X ≫ P) ≫ F i) (X ≫ ![fst _ _, snd _ _] i) := fun X i => by
    have := (hG.comp_right (Pi.π _ i)).comp_left (X ≫ Pi.lift ![fst _ _, snd _ _])
    simpa [P] using this
  have slot : ∀ {M : SSet.{u + 1}}, IsCompatibleWithColimitsOfShape M (𝟙 _) q →
      ∀ (i : Fin 2) (y : (fibre q (NFin.pt 1) : SSet.{u + 1}) _⦋0⦌)
      (X : (fibre q (NFin.pt 1) : SSet.{u + 1}) ⟶
        (fibre q (NFin.pt 1) : SSet.{u + 1}) ⊗ fibre q (NFin.pt 1)),
      X ≫ ![fst _ _, snd _ _] i = 𝟙 _ →
      (∀ j, j ≠ i → X ≫ ![fst _ _, snd _ _] j = SSet.const y) →
      ∀ {k : M ⊗ Δ[1] ⟶ (fibre q (NFin.pt 1) : SSet.{u + 1})} {z},
        IsColimitCylinder k z →
          IsColimitCylinder (k ≫ X ≫ P ≫ T) ((X ≫ P ≫ T).app _ z) := by
    intro M hM i y X hi hj k z hk
    refine isColimitCocone_iff_isColimitCylinder.1
      (hM.2 2 (NFin.pt 2) (NFin.pt 1) (fun _ => NFin.pt 1)
        (NFin.rho 2) (NFin.fold 2) (fun _ => ⟨rfl, isCoCartesianEdge_id _⟩) rfl i (fun _ => y)
        (X ≫ P ≫ T) ⟨F, T, X ≫ P, hF, hT, (Category.assoc _ _ _).symm, ?_, fun j => ?_⟩
        k z (isColimitCocone_iff_isColimitCylinder.2 hk))
    · simpa [hi] using hP X i
    · simpa [hj j.1 j.2] using hP X j.1
  obtain ⟨Ha, ea, -⟩ := hka'.exists_homotopy
  obtain ⟨Hb, eb, -⟩ := hkb'.exists_homotopy
  have h₁a : ι₁ ≫ ka = const za := ea ▸ Ha.h₁
  have h₁b : ι₁ ≫ kb = const zb := eb ▸ Hb.h₁
  -- the pair of colimits, seen in the fibre over two points
  let k₂ : (K ⊗ L) ⊗ Δ[1] ⟶ (fibre q (NFin.pt 2) : SSet.{u + 1}) := pairCylinder ka kb ≫ P
  have hpair : ι₁ ≫ pairCylinder ka kb = const ((za, zb) : ((fibre q (NFin.pt 1) :
      SSet.{u + 1}) ⊗ fibre q (NFin.pt 1)).obj (op ⦋0⦌)) := by
    simp only [pairCylinder, CartesianMonoidalCategory.comp_lift, ι₁_comp_assoc, h₁a, h₁b,
      comp_const]
    rfl
  have hk₂ : ι₁ ≫ k₂ = const (P.app _ (za, zb)) := by
    rw [show ι₁ ≫ k₂ = (ι₁ ≫ pairCylinder ka kb) ≫ P from (Category.assoc _ _ _).symm, hpair]
    exact const_comp _ _
  have hcol₂ : IsColimitCylinder k₂ (P.app _ (za, zb)) := by
    refine IsColimitCylinder.of_pi hFe hk₂ fun i ↦ ?_
    have hi : AreEquivalentMaps (P ≫ F i) (![fst _ _, snd _ _] i) := by
      obtain ⟨J, hJ⟩ := areNaturallyEquivalent_iff.1 (hP (𝟙 _) i)
      simpa using AreEquivalentMaps.of_homotopy J hJ
    have key := (IsColimitCylinder.comp_iff_of_equivalent hpair hi).2 (by
      fin_cases i
      · exact cast (by simp [pairCylinder]; rfl) (hka'.fst_whiskerRight (fun x ↦ hLc _ x))
      · exact cast (by simp [pairCylinder]; rfl) (hkb'.snd_whiskerRight (fun x ↦ hKc _ x)))
    have e : k₂ ≫ F i = pairCylinder ka kb ≫ P ≫ F i := Category.assoc _ _ _
    show IsColimitCylinder (k₂ ≫ Pi.lift F ≫ Pi.π _ i) _
    rw [Pi.lift_π, e]
    exact key
  have himage : IsColimitCylinder (k₂ ≫ T) (T.app _ (P.app _ (za, zb))) := by
    rw [show k₂ ≫ T = pairCylinder ka kb ≫ P ≫ T from Category.assoc _ _ _]
    refine isColimitCylinder_pairCylinder (P ≫ T) h₁a h₁b ?_ fun x => ?_
    · have h := slot hK 0 zb (lift (𝟙 _) (SSet.const zb)) (lift_fst _ _) (fun j hj => by
        obtain rfl : j = 1 := by omega
        exact lift_snd _ _) hka'
      have hz : (lift (𝟙 _) (SSet.const zb) : (fibre q (NFin.pt 1) : SSet.{u + 1}) ⟶
          (fibre q (NFin.pt 1) : SSet.{u + 1}) ⊗ fibre q (NFin.pt 1)).app _ za = (za, zb) :=
        Prod.ext rfl (app_vertex_const zb za)
      rw [← hz]
      exact h
    · have h := slot hL 1 ((ι₀ ≫ ka).app _ x) (lift (SSet.const ((ι₀ ≫ ka).app _ x)) (𝟙 _))
        (lift_snd _ _) (fun j hj => by
          obtain rfl : j = 0 := by omega
          exact lift_fst _ _) hkb'
      have hz : (lift (SSet.const ((ι₀ ≫ ka).app _ x)) (𝟙 _) :
          (fibre q (NFin.pt 1) : SSet.{u + 1}) ⟶
          (fibre q (NFin.pt 1) : SSet.{u + 1}) ⊗ fibre q (NFin.pt 1)).app _ zb =
            ((ι₀ ≫ ka).app _ x, zb) :=
        Prod.ext (by exact app_vertex_const ((ι₀ ≫ ka).app _ x) zb) rfl
      rw [← hz]
      exact h
  refine PreservesColimitOf.congr_diagram
    (PreservesColimitOf.of_isColimitCylinder (k := k₂) rfl hcol₂ himage) ?_
  refine AreEquivalentMaps.of_postcomp hFe (.pi fun i ↦ ?_)
  have hi : AreEquivalentMaps ((ι₀ ≫ k₂) ≫ F i)
      ((ι₀ ≫ pairCylinder ka kb) ≫ ![fst _ _, snd _ _] i) := by
    obtain ⟨J, hJ⟩ := areNaturallyEquivalent_iff.1 (hP (ι₀ ≫ pairCylinder ka kb) i)
    rw [show (ι₀ ≫ k₂) ≫ F i = ((ι₀ ≫ pairCylinder ka kb) ≫ P) ≫ F i by
      simp only [k₂, Category.assoc]]
    exact AreEquivalentMaps.of_homotopy J hJ
  fin_cases i
  · simpa [pairCylinder, hka] using hi.trans (by simpa [pairCylinder, hka] using h₀.symm)
  · simpa [pairCylinder, hkb] using hi.trans (by simpa [pairCylinder, hkb] using h₁.symm)

namespace Rectification

open Canon (SegalGamma)

variable (hq : IsSymmetricMonoidal q)
  (hV : ∀ K : SSet.{u + 1}, (∀ m, Small.{u} (K.obj m)) →
    IsCompatibleWithColimitsOfShape K (𝟙 _) q)

/-- The tensor product of the straightened quasicategory keeps the colimit of a diagram on a
product whose coordinates depend on one variable each. -/
theorem preservesColimitOf_straighten_tensor_prod {K L : SSet.{u + 1}}
    (hK : IsCompatibleWithColimitsOfShape K (𝟙 _) q)
    (hL : IsCompatibleWithColimitsOfShape L (𝟙 _) q)
    (hKc : ∀ (X : SSet.{u + 1}) [Quasicategory X] (x : X _⦋0⦌),
      IsColimitCylinder (const x : K ⊗ Δ[1] ⟶ X) x)
    (hLc : ∀ (X : SSet.{u + 1}) [Quasicategory X] (x : X _⦋0⦌),
      IsColimitCylinder (const x : L ⊗ Δ[1] ⟶ X) x)
    (a : K ⟶ (symmetricMonoidal hq).underlying) (b : L ⟶ (symmetricMonoidal hq).underlying)
    {d : K ⊗ L ⟶ (symmetricMonoidal hq).diagram.obj (SegalGamma.mk 2)}
    (h₀ : AreEquivalentMaps (d ≫ (symmetricMonoidal hq).projMap 0) (fst K L ≫ a))
    (h₁ : AreEquivalentMaps (d ≫ (symmetricMonoidal hq).projMap 1) (snd K L ≫ b)) :
    PreservesColimitOf (symmetricMonoidal hq).tensor d := by
  let S := symmetricMonoidal hq
  let ε : ∀ m, S.diagram.obj (SegalGamma.mk m) ⟶ (fibre q (NFin.pt m) : SSet.{u + 1}) :=
    fun m ↦ evalFibre q (FinPtd.of.{u + 1} m)
  have hε : ∀ m, IsCategoricalEquivalence_o (ε m) := (comparison_straighten hq).1
  have hnat : ∀ {m k : ℕ} (g : SegalGamma.mk m ⟶ SegalGamma.mk k)
      (F : (fibre q (NFin.pt m) : SSet.{u + 1}) ⟶ fibre q (NFin.pt k)),
      IsAssociatedFunctor q (nerve.edgeMk (g.toFun : FinPtd.of m ⟶ FinPtd.of k)) F →
        AreNaturallyEquivalent (S.diagram.map g ≫ ε k) (ε m ≫ F) :=
    (comparison_straighten hq).2
  have := S.isQuasicategory
  have hc := hq.isCoCartesianFibration
  have := hc.1
  have : ∀ m, Quasicategory (fibre q (NFin.pt m) : SSet.{u + 1}) := fun m => quasicategory_fibre q _
  obtain ⟨F, hF, hE⟩ := hq.segal 2
  obtain ⟨T, hT⟩ := hc.exists_isAssociatedFunctor (NFin.fold 2)
  obtain ⟨-, hQ, G, hG₀, hG⟩ := hE
  have hFe : IsCategoricalEquivalence_o (Pi.lift F) :=
    ⟨G, areNaturallyEquivalent_iff.1 hG₀, areNaturallyEquivalent_iff.1 hG⟩
  have coord : ∀ i, AreEquivalentMaps ((d ≫ ε 2) ≫ F i) ((d ≫ S.projMap i) ≫ ε 1) := fun i ↦ by
    obtain ⟨J, hJ⟩ := areNaturallyEquivalent_iff.1
      (hnat (Canon.SegalGamma.proj 2 i) (F i) (hF i))
    simpa using ((AreEquivalentMaps.of_homotopy J hJ).precomp d).symm
  have key := preservesColimitOf_fold_prod hq hK hL hKc hLc hF hFe hT hG (a ≫ ε 1) (b ≫ ε 1)
    ((coord 0).trans (by simpa using h₀.postcomp (ε 1)))
    ((coord 1).trans (by simpa using h₁.postcomp (ε 1)))
  intro k z hk hcol
  obtain ⟨H, eH, -⟩ := hcol.exists_homotopy
  have hk₁ : ι₁ ≫ k = const z := eH ▸ H.h₁
  have h₂ := key (k ≫ ε 2) ((ε 2).app _ z) (by rw [← Category.assoc, hk])
    ((isColimitCylinder_comp_iff_of_isCategoricalEquivalence (hε 2) hk₁).2 hcol)
  obtain ⟨J, hJ⟩ := areNaturallyEquivalent_iff.1 (hnat ⟨fun _ => some 0⟩ T hT)
  refine (isColimitCylinder_comp_iff_of_isCategoricalEquivalence (hε 1)
    (by rw [← Category.assoc, hk₁, SSet.const_comp])).1 ?_
  rw [Category.assoc] at h₂ ⊢
  exact (IsColimitCylinder.comp_iff_of_equivalent hk₁ (AreEquivalentMaps.of_homotopy J hJ)).2 h₂

include hV in
/-- Diagrams on small shapes have colimits in every straightened value. -/
theorem exists_isColimitCylinder_straighten_small {K : SSet.{u + 1}}
    (hK : ∀ d, Small.{u} (K.obj d)) {m : ℕ}
    (d : K ⟶ (symmetricMonoidal hq).diagram.obj (SegalGamma.mk m)) :
    ∃ k z, ι₀ ≫ k = d ∧ IsColimitCylinder k z :=
  exists_isColimitCylinder_straighten hq (hV K hK) d

include hV in
/-- The maps to `⟨1⟩` keep the colimit of a diagram on a product of small shapes whose coordinates
depend on one variable each. -/
theorem preservesColimitOf_straighten_map_one_piShape : ∀ {m : ℕ} (K : Fin m → SSet.{u + 1})
    (_ : ∀ j d, Small.{u} ((K j).obj d))
    (_ : ∀ j (X : SSet.{u + 1}) [Quasicategory X] (x : X _⦋0⦌),
      IsColimitCylinder (const x : K j ⊗ Δ[1] ⟶ X) x)
    (a : ∀ j, K j ⟶ (symmetricMonoidal hq).underlying)
    (f : SegalGamma.mk m ⟶ SegalGamma.mk 1)
    {d : piShape K ⟶ (symmetricMonoidal hq).diagram.obj (SegalGamma.mk m)}
    (_ : ∀ j, AreEquivalentMaps (d ≫ (symmetricMonoidal hq).projMap j)
      (piShape.proj K j ≫ a j)),
    PreservesColimitOf ((symmetricMonoidal hq).diagram.map f) d := by
  let C := symmetricMonoidal hq
  have := C.isQuasicategory
  intro m
  induction m with
  | zero =>
    intro K hsm hc a f d _
    let x := d.app (op ⦋0⦌) (fun j : Fin 0 ↦ j.elim0)
    have hd : AreEquivalentMaps (const x) d := C.areEquivalentMaps_of_proj fun i ↦ i.elim0
    refine PreservesColimitOf.congr_diagram ?_ hd
    exact PreservesColimitOf.of_isColimitCylinder (k := const x) (comp_const _ _)
      (isColimitCylinder_const_piShape K hc _ _)
      (by rw [const_comp]; exact isColimitCylinder_const_piShape K hc _ _)
  | succ m ih =>
    intro K hsm hc a g d hd
    let K' : Fin m → SSet.{u + 1} := fun j ↦ K (Fin.castSucc j)
    let L := K (Fin.last m)
    have hK' : ∀ d, Small.{u} ((piShape K').obj d) :=
      have : ∀ j d, Small.{u} ((K' j).obj d) := fun j ↦ hsm _
      small_piShape K'
    have hc' : ∀ (X : SSet.{u + 1}) [Quasicategory X] (x : X _⦋0⦌),
        IsColimitCylinder (const x : piShape K' ⊗ Δ[1] ⟶ X) x :=
      isColimitCylinder_const_piShape K' fun j ↦ hc _
    rw [← (piShape.succIso K).inv_hom_id_assoc d]
    refine PreservesColimitOf.precomp_iso ?_ (piShape.succIso K).inv
    obtain ⟨d', hd'⟩ : ∃ d' : piShape K' ⊗ L ⟶ C.diagram.obj (SegalGamma.mk (m + 1)),
        d' = (piShape.succIso K).hom ≫ d := ⟨_, rfl⟩
    rw [← hd']
    have hlast : AreEquivalentMaps (d' ≫ C.projMap (Fin.last m))
        (snd _ _ ≫ a (Fin.last m)) := by
      have h := (hd (Fin.last m)).precomp (piShape.succIso K).hom
      rw [← Category.assoc, ← hd', reassoc_of% piShape.succIso_hom_proj_last] at h
      exact h
    have hcast : ∀ i : Fin m, AreEquivalentMaps (d' ≫ C.projMap (Fin.castSucc i))
        (fst _ _ ≫ piShape.proj K' i ≫ a (Fin.castSucc i)) := fun i ↦ by
      have h := (hd (Fin.castSucc i)).precomp (piShape.succIso K).hom
      rw [← Category.assoc, ← hd', reassoc_of% piShape.succIso_hom_proj_castSucc] at h
      exact h
    obtain ⟨d'', hd''⟩ := C.exists_proj_equivalent
      (fun i ↦ piShape.proj K' i ≫ a (Fin.castSucc i))
    let fL : SegalGamma.mk (m + 1) ⟶ SegalGamma.mk m := ⟨Fin.lastCases none some⟩
    let g' : SegalGamma.mk m ⟶ SegalGamma.mk 1 := ⟨fun i ↦ g.toFun i.castSucc⟩
    have hfL : ∀ i, C.diagram.map fL ≫ C.projMap i = C.projMap i.castSucc := fun i ↦ by
      rw [Canon.SymmetricMonoidalQuasicategory.projMap, ← Functor.map_comp]
      congr 1
      refine SegalGamma.Hom.ext (funext fun j ↦ ?_)
      induction j using Fin.lastCases with
      | last => simp [CategoryStruct.comp, SegalGamma.proj, fL, (Fin.castSucc_lt_last i).ne']
      | cast j => simp [CategoryStruct.comp, SegalGamma.proj, fL]
    have hdL : AreEquivalentMaps (fst _ L ≫ d'') (d' ≫ C.diagram.map fL) :=
      C.areEquivalentMaps_of_proj fun i ↦ by
        rw [Category.assoc, Category.assoc, hfL i]
        exact ((hd'' i).precomp (fst _ L)).trans (hcast i).symm
    have hg' : PreservesColimitOf (C.diagram.map g') d'' :=
      ih K' (fun j ↦ hsm _) (fun j ↦ hc _) (fun j ↦ a (Fin.castSucc j)) g' hd''
    have hforget : PreservesColimitOf (C.diagram.map fL ≫ C.diagram.map g') d' :=
      (C.preservesColimitOf_of_proj fun i ↦ hfL i ▸ C.preservesColimitOf_proj d' _).comp
        ((PreservesColimitOf.fst_comp (fun x ↦ hc (Fin.last m) _ x)
          (fun x ↦ hc (Fin.last m) _ x)
          (exists_isColimitCylinder_straighten_small hq hV hK' d'') hg').congr_diagram hdL)
    rcases hg : g.toFun (Fin.last m) with _ | v
    · rw [show g = fL ≫ g' by
        refine SegalGamma.Hom.ext (funext fun j ↦ ?_)
        induction j using Fin.lastCases with
        | last => simp [CategoryStruct.comp, fL, hg]
        | cast j => simp [CategoryStruct.comp, fL, g'], Functor.map_comp]
      exact hforget
    let h : SegalGamma.mk (m + 1) ⟶ SegalGamma.mk 2 :=
      ⟨Fin.lastCases (some 1) fun i ↦ (g.toFun i.castSucc).map fun _ ↦ 0⟩
    have h₀ : C.diagram.map h ≫ C.projMap 0 = C.diagram.map fL ≫ C.diagram.map g' := by
      rw [Canon.SymmetricMonoidalQuasicategory.projMap, ← Functor.map_comp, ← Functor.map_comp]
      congr 1
      refine SegalGamma.Hom.ext (funext fun j ↦ ?_)
      induction j using Fin.lastCases with
      | last => simp [CategoryStruct.comp, SegalGamma.proj, h, fL]
      | cast j =>
        cases hj : g.toFun j.castSucc <;>
          simp [CategoryStruct.comp, SegalGamma.proj, h, fL, g', hj, Fin.fin_one_eq_zero]
    have h₁ : C.diagram.map h ≫ C.projMap 1 = C.projMap (Fin.last m) := by
      rw [Canon.SymmetricMonoidalQuasicategory.projMap, ← Functor.map_comp]
      congr 1
      refine SegalGamma.Hom.ext (funext fun j ↦ ?_)
      induction j using Fin.lastCases with
      | last => simp [CategoryStruct.comp, SegalGamma.proj, h]
      | cast j =>
        cases hj : g.toFun j.castSucc <;>
          simp [CategoryStruct.comp, SegalGamma.proj, h, hj, (Fin.castSucc_lt_last j).ne]
    rw [show g = h ≫ (⟨fun _ ↦ some 0⟩ : SegalGamma.mk 2 ⟶ SegalGamma.mk 1) by
      refine SegalGamma.Hom.ext (funext fun j ↦ ?_)
      induction j using Fin.lastCases with
      | last => simp [CategoryStruct.comp, h, hg, Fin.fin_one_eq_zero v]
      | cast j =>
        cases hj : g.toFun j.castSucc <;>
          simp [CategoryStruct.comp, h, hj, Fin.fin_one_eq_zero], Functor.map_comp]
    refine PreservesColimitOf.comp (C.preservesColimitOf_of_proj fun i ↦ ?_)
      (preservesColimitOf_straighten_tensor_prod hq (hV _ hK') (hV _ (hsm _))
        hc' (hc _) (d'' ≫ C.diagram.map g') (a (Fin.last m)) ?_ ?_)
    · fin_cases i
      · exact h₀ ▸ hforget
      · exact h₁ ▸ C.preservesColimitOf_proj d' _
    · rw [Category.assoc, h₀]
      simpa using (hdL.postcomp (C.diagram.map g')).symm
    · rw [Category.assoc, h₁]
      exact hlast

include hV in
/-- All maps of finite pointed sets keep the colimit of a diagram on a product of small shapes, over
each of which constant cylinders are colimits, whose `j`-th coordinate depends on the `j`-th
variable alone. -/
theorem preservesColimitOf_straighten_map_piShape {m : ℕ} (K : Fin m → SSet.{u + 1})
    (hsmall : ∀ j d, Small.{u} ((K j).obj d))
    (hconst : ∀ j (X : SSet.{u + 1}) [Quasicategory X] (x : X _⦋0⦌),
      IsColimitCylinder (const x : K j ⊗ Δ[1] ⟶ X) x)
    (a : ∀ j, K j ⟶ (symmetricMonoidal hq).underlying) {Y : SegalGamma}
    (f : SegalGamma.mk m ⟶ Y)
    {d : piShape K ⟶ (symmetricMonoidal hq).diagram.obj (SegalGamma.mk m)}
    (hd : ∀ j, AreEquivalentMaps (d ≫ (symmetricMonoidal hq).projMap j)
      (piShape.proj K j ≫ a j)) :
    PreservesColimitOf ((symmetricMonoidal hq).diagram.map f) d := by
  have := (symmetricMonoidal hq).isQuasicategory
  obtain ⟨k, rfl⟩ : ∃ k, Y = SegalGamma.mk k := ⟨Y.card, rfl⟩
  refine (symmetricMonoidal hq).preservesColimitOf_of_proj fun i ↦ ?_
  rw [Canon.SymmetricMonoidalQuasicategory.projMap, ← Functor.map_comp]
  exact preservesColimitOf_straighten_map_one_piShape hq hV K hsmall hconst a _ hd

end Rectification

end InfinityCat

end
