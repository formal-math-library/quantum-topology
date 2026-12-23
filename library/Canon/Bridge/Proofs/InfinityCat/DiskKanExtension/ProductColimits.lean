/-
Colimits over products of diagrams in the values of a symmetric monoidal quasicategory.
-/
import Canon.Bridge.Proofs.InfinityCat.RelativeNerveComposite.BarColimits
import Canon.Bridge.Proofs.InfinityCat.SiftedShapes
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.GoodColimits

/-!
# Colimits of diagrams given member by member on a product

In a symmetric monoidal quasicategory whose tensor product preserves colimits in each variable,
a diagram at `⟨n⟩` on a product of `n` weakly contractible shapes whose components are diagrams on
the factors has a colimit, that of the components, and every map of the diagram of quasicategories
preserves it.

See more: Lurie, *Higher algebra*, Proposition 3.1.1.20; *Higher topos theory*, 4.4.4.10.

## Main definitions and results

* `Canon.SymmetricMonoidalQuasicategory.TensorPreserves`
* `Canon.SymmetricMonoidalQuasicategory.exists_isColimitCylinder_of_factors`
* `Canon.SymmetricMonoidalQuasicategory.preservesColimitOf_map_of_factors`
-/

universe u

open CategoryTheory MonoidalCategory Limits Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)

noncomputable section

namespace Canon.SymmetricMonoidalQuasicategory

open SSet

variable (C : SymmetricMonoidalQuasicategory.{u})

/-- A map pairing two objects of the underlying quasicategory into the value at `⟨2⟩`. -/
def IsPairing (G : C.underlying ⊗ C.underlying ⟶ C.diagram.obj (SegalGamma.mk 2)) : Prop :=
  AreEquivalentMaps (G ≫ C.projMap 0) (fst _ _) ∧ AreEquivalentMaps (G ≫ C.projMap 1) (snd _ _)

/-- Tensoring with an object *preserves the colimits of shape* `K`. -/
def TensorPreserves (K : SSet.{u}) : Prop :=
  ∀ G, C.IsPairing G → ∀ (y : C.underlying _⦋0⦌) (d : K ⟶ C.underlying),
    PreservesColimitOf (lift (const y) (𝟙 _) ≫ G ≫ C.tensor) d

variable {C}

/-- A constant map has its value at every vertex. -/
theorem app_vertex_const {X Y : SSet.{u}} (y : Y _⦋0⦌) (x : X _⦋0⦌) :
    (const y : X ⟶ Y).app _ x = y := by
  change Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y = y
  rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _)]
  exact Y.map_id_apply _ y

/-- A pairing exists. -/
theorem exists_isPairing : ∃ G, C.IsPairing G := by
  obtain ⟨G, hG⟩ := C.exists_proj_equivalent ![fst C.underlying C.underlying, snd _ _]
  exact ⟨G, hG 0, hG 1⟩

/-- The exchange of the two points of `⟨2⟩`. -/
def exchange : SegalGamma.mk 2 ⟶ SegalGamma.mk 2 :=
  ⟨fun i ↦ some (Fin.rev i)⟩

/-- Tensoring in the other variable preserves the same colimits. -/
theorem TensorPreserves.left {K : SSet.{u}} (hK : C.TensorPreserves K)
    {G : C.underlying ⊗ C.underlying ⟶ C.diagram.obj (SegalGamma.mk 2)} (hG : C.IsPairing G)
    (y : C.underlying _⦋0⦌) (d : K ⟶ C.underlying) :
    PreservesColimitOf (lift (𝟙 _) (const y) ≫ G ≫ C.tensor) d := by
  have := C.isQuasicategory
  let σ : C.underlying ⊗ C.underlying ⟶ C.underlying ⊗ C.underlying := lift (snd _ _) (fst _ _)
  have h₀ : C.diagram.map exchange ≫ C.projMap 0 = C.projMap 1 := by
    rw [projMap, ← Functor.map_comp]
    congr 1
    refine SegalGamma.Hom.ext (funext fun j ↦ ?_)
    fin_cases j <;> rfl
  have h₁ : C.diagram.map exchange ≫ C.projMap 1 = C.projMap 0 := by
    rw [projMap, ← Functor.map_comp]
    congr 1
    refine SegalGamma.Hom.ext (funext fun j ↦ ?_)
    fin_cases j <;> rfl
  have e : AreEquivalentMaps (σ ≫ G) (G ≫ C.diagram.map exchange) := by
    refine C.areEquivalentMaps_of_proj fun i ↦ ?_
    rw [Category.assoc, Category.assoc]
    fin_cases i
    · refine (hG.1.precomp σ).trans (AreEquivalentMaps.trans (.of_eq ?_) ((hG.2).symm.trans
        (.of_eq (by rw [← h₀]; rfl))))
      exact CartesianMonoidalCategory.lift_fst _ _
    · refine (hG.2.precomp σ).trans (AreEquivalentMaps.trans (.of_eq ?_) ((hG.1).symm.trans
        (.of_eq (by rw [← h₁]; rfl))))
      exact CartesianMonoidalCategory.lift_snd _ _
  have ht : C.diagram.map exchange ≫ C.tensor = C.tensor := by
    rw [tensor, ← Functor.map_comp]
    congr 1
  refine (hK G hG y d).congr_map ?_
  have e' := (e.postcomp C.tensor).precomp (lift (𝟙 _) (const y))
  rw [Category.assoc G, ht, Category.assoc σ] at e'
  refine AreEquivalentMaps.trans (.of_eq ?_) e'
  rw [← Category.assoc (lift (𝟙 C.underlying) (const y))]
  congr 1

/-- Over a product of weakly contractible shapes a diagram in the value at `⟨2⟩` given by two
diagrams on the factors has its colimit kept by the tensor product. -/
theorem preservesColimitOf_tensor_of_pair {A B : SSet.{u}}
    (hA : ∀ {m : ℕ} (x : (C.diagram.obj (SegalGamma.mk m)) _⦋0⦌),
      IsColimitCylinder (const x : A ⊗ Δ[1] ⟶ _) x)
    (hB : ∀ {m : ℕ} (x : (C.diagram.obj (SegalGamma.mk m)) _⦋0⦌),
      IsColimitCylinder (const x : B ⊗ Δ[1] ⟶ _) x)
    (hA' : C.TensorPreserves A) (hB' : C.TensorPreserves B)
    {a : A ⟶ C.underlying} {b : B ⟶ C.underlying}
    (ha : ∃ k z, ι₀ ≫ k = a ∧ IsColimitCylinder k z)
    (hb : ∃ k z, ι₀ ≫ k = b ∧ IsColimitCylinder k z)
    {d : A ⊗ B ⟶ C.diagram.obj (SegalGamma.mk 2)}
    (h₀ : AreEquivalentMaps (d ≫ C.projMap 0) (fst _ _ ≫ a))
    (h₁ : AreEquivalentMaps (d ≫ C.projMap 1) (snd _ _ ≫ b)) :
    PreservesColimitOf C.tensor d := by
  have := C.isQuasicategory
  obtain ⟨G, hG⟩ := exists_isPairing (C := C)
  obtain ⟨k₀, z₀, hk₀, hc₀⟩ := ha
  obtain ⟨k₁, z₁, hk₁, hc₁⟩ := hb
  obtain ⟨H₀, e₀, -⟩ := hc₀.exists_homotopy
  obtain ⟨H₁, e₁, -⟩ := hc₁.exists_homotopy
  have hk₀' : ι₁ ≫ k₀ = const z₀ := e₀ ▸ H₀.h₁
  have hk₁' : ι₁ ≫ k₁ = const z₁ := e₁ ▸ H₁.h₁
  let k := pairCylinder k₀ k₁
  let zz : (C.underlying ⊗ C.underlying) _⦋0⦌ := (z₀, z₁)
  have hk : ι₁ ≫ k = const zz := by
    rw [CartesianMonoidalCategory.comp_lift, ι₁_comp_assoc, ι₁_comp_assoc, hk₀', hk₁', comp_const,
      comp_const]
    exact SSet.hom_ext fun _ ↦ rfl
  have hkG : ι₁ ≫ k ≫ G = const (G.app _ zz) := by
    rw [← Category.assoc, hk]
    exact const_comp _ _
  have hd : AreEquivalentMaps (ι₀ ≫ k ≫ G) d := by
    refine C.areEquivalentMaps_of_proj fun i ↦ ?_
    fin_cases i
    · refine AreEquivalentMaps.trans ?_ h₀.symm
      have := hG.1.precomp (ι₀ ≫ k)
      simp only [← Category.assoc] at this ⊢
      refine this.trans (.of_eq ?_)
      rw [Category.assoc, CartesianMonoidalCategory.lift_fst, ι₀_comp_assoc, hk₀]
    · refine AreEquivalentMaps.trans ?_ h₁.symm
      have := hG.2.precomp (ι₀ ≫ k)
      simp only [← Category.assoc] at this ⊢
      refine this.trans (.of_eq ?_)
      rw [Category.assoc, CartesianMonoidalCategory.lift_snd, ι₀_comp_assoc, hk₁]
  refine PreservesColimitOf.congr_diagram ?_ hd
  refine PreservesColimitOf.of_isColimitCylinder (k := k ≫ G) rfl
    ((C.isColimitCylinder_iff_proj hkG).2 fun i ↦ ?_) ?_
  · rw [Category.assoc]
    show IsColimitCylinder (k ≫ G ≫ C.projMap i) ((G ≫ C.projMap i).app _ zz)
    fin_cases i
    · refine (IsColimitCylinder.comp_iff_of_equivalent hk hG.1).2 ?_
      rw [CartesianMonoidalCategory.lift_fst]
      exact hc₀.fst_whiskerRight fun x ↦ hB x
    · refine (IsColimitCylinder.comp_iff_of_equivalent hk hG.2).2 ?_
      rw [CartesianMonoidalCategory.lift_snd]
      exact hc₁.snd_whiskerRight fun x ↦ hA x
  · rw [Category.assoc]
    show IsColimitCylinder (pairCylinder k₀ k₁ ≫ G ≫ C.tensor) ((G ≫ C.tensor).app _ zz)
    refine isColimitCylinder_pairCylinder (G ≫ C.tensor) hk₀' hk₁' ?_ fun v ↦ ?_
    · have h := hA'.left hG z₁ a k₀ z₀ hk₀ hc₀
      refine (congrArg (IsColimitCylinder _) ?_).mp h
      exact congrArg ((G ≫ C.tensor).app _) (Prod.ext rfl (app_vertex_const z₁ z₀))
    · have h := hB' G hG ((ι₀ ≫ k₀).app _ v) b k₁ z₁ hk₁ hc₁
      refine (congrArg (IsColimitCylinder _) ?_).mp h
      exact congrArg ((G ≫ C.tensor).app _)
        (Prod.ext (app_vertex_const ((ι₀ ≫ k₀).app _ v) z₁) rfl)

variable (C) (Q : SSet.{u} → Prop)

/-- A class of weakly contractible shapes closed under finite products along which tensoring
preserves colimits. -/
structure IsGoodShapes : Prop where
  const : ∀ {K : SSet.{u}}, Q K → ∀ {m : ℕ} (x : (C.diagram.obj (SegalGamma.mk m)) _⦋0⦌),
    IsColimitCylinder (const x : K ⊗ Δ[1] ⟶ _) x
  tensor : ∀ {K : SSet.{u}}, Q K → C.TensorPreserves K
  prod : ∀ {n : ℕ} (L : Fin n → SSet.{u}), (∀ i, Q (L i)) → Q (∏ᶜ L)

variable {C Q}

/-- A component of a colimit cylinder on a product of weakly contractible shapes. -/
theorem isColimitCylinder_π_whiskerRight (hQ : C.IsGoodShapes Q) :
    ∀ {n : ℕ} (L : Fin n → SSet.{u}), (∀ i, Q (L i)) → ∀ (i : Fin n)
      {k : L i ⊗ Δ[1] ⟶ C.underlying} {z : C.underlying _⦋0⦌}, IsColimitCylinder k z →
      IsColimitCylinder (Pi.π L i ▷ Δ[1] ≫ k) z := by
  have := C.isQuasicategory
  intro n
  induction n with
  | zero => exact fun L _ i ↦ i.elim0
  | succ n ih =>
    intro L hL i k z hk
    have := isIso_pi_lift_cases L
    let φ := (Pi.lift (Fin.cases (fst _ _) fun i ↦ snd _ _ ≫ Pi.π (fun i : Fin n ↦ L i.succ) i) :
      L 0 ⊗ ∏ᶜ (fun i : Fin n ↦ L i.succ) ⟶ ∏ᶜ L)
    obtain ⟨H, eH, -⟩ := hk.exists_homotopy
    have h₁ : ι₁ ≫ Pi.π L i ▷ Δ[1] ≫ k = const z := by
      rw [ι₁_comp_assoc, ← eH, H.h₁, comp_const]
    refine (IsColimitCylinder.precomp_iff_rightAnodyne h₁ φ (rightAnodyne.of_isIso φ)).1 ?_
    rw [← comp_whiskerRight_assoc, Pi.lift_π]
    cases i using Fin.cases with
    | zero => exact hk.fst_whiskerRight fun x ↦ hQ.const (hQ.prod _ fun j ↦ hL j.succ) (m := 1) x
    | succ i =>
      have h := (ih (fun j : Fin n ↦ L j.succ) (fun j ↦ hL j.succ) i hk).snd_whiskerRight
        (L := L 0) fun x ↦ hQ.const (hL 0) (m := 1) x
      rw [← comp_whiskerRight_assoc] at h
      exact h

/-- A diagram given member by member on a product of weakly contractible shapes has a colimit
when the members have. -/
theorem exists_isColimitCylinder_of_factors (hQ : C.IsGoodShapes Q) {n : ℕ}
    (L : Fin n → SSet.{u}) (hL : ∀ i, Q (L i)) (a : ∀ i, L i ⟶ C.underlying)
    (ha : ∀ i, ∃ k z, ι₀ ≫ k = a i ∧ IsColimitCylinder k z)
    (d : ∏ᶜ L ⟶ C.diagram.obj (SegalGamma.mk n))
    (hd : ∀ i, AreEquivalentMaps (d ≫ C.projMap i) (Pi.π L i ≫ a i)) :
    ∃ k z, ι₀ ≫ k = d ∧ IsColimitCylinder k z := by
  have := C.isQuasicategory
  refine C.exists_isColimitCylinder_of_proj d fun i ↦ ?_
  obtain ⟨k, z, hk, hc⟩ := ha i
  obtain ⟨k', z', hk', hc'⟩ := InfinityCat.exists_isColimitCylinder_congr (hd i).symm
    (k := Pi.π L i ▷ Δ[1] ≫ k) (by rw [ι₀_comp_assoc, hk])
      (isColimitCylinder_π_whiskerRight hQ L hL i hc)
  obtain ⟨H', -, hH'⟩ := hc'.exists_homotopy
  exact hk' ▸ ⟨_, hH'⟩

/-- The maps to `⟨1⟩` keep the colimits of diagrams given member by member. -/
theorem preservesColimitOf_map_one_of_factors (hQ : C.IsGoodShapes Q) : ∀ {n : ℕ}
    (g : SegalGamma.mk n ⟶ SegalGamma.mk 1)
    (L : Fin n → SSet.{u}), (∀ i, Q (L i)) → ∀ (a : ∀ i, L i ⟶ C.underlying),
    (∀ i, ∃ k z, ι₀ ≫ k = a i ∧ IsColimitCylinder k z) →
    ∀ (d : ∏ᶜ L ⟶ C.diagram.obj (SegalGamma.mk n)),
      (∀ i, AreEquivalentMaps (d ≫ C.projMap i) (Pi.π L i ≫ a i)) →
      PreservesColimitOf (C.diagram.map g) d := by
  have := C.isQuasicategory
  intro n
  induction n with
  | zero =>
    intro g L hL a _ d _
    let t : (Δ[0] : SSet.{u}) ⟶ ∏ᶜ L := Pi.lift fun i ↦ i.elim0
    let x := d.app _ (t.app (op ⦋0⦌) (stdSimplex.objEquiv.symm (𝟙 _)))
    have hd : AreEquivalentMaps (const x) d := C.areEquivalentMaps_of_proj fun i ↦ i.elim0
    refine PreservesColimitOf.congr_diagram ?_ hd
    refine PreservesColimitOf.of_isColimitCylinder (k := const x) (comp_const _ _)
      (hQ.const (hQ.prod L hL) x) ?_
    rw [const_comp]
    exact hQ.const (hQ.prod L hL) _
  | succ n ih =>
    intro g L hL a ha d hd
    let L' : Fin n → SSet.{u} := fun i ↦ L i.succ
    let fT : SegalGamma.mk (n + 1) ⟶ SegalGamma.mk n := ⟨Fin.cases none some⟩
    let g' : SegalGamma.mk n ⟶ SegalGamma.mk 1 := ⟨fun i ↦ g.toFun i.succ⟩
    have hfT : ∀ i, C.diagram.map fT ≫ C.projMap i = C.projMap i.succ := fun i ↦ by
      rw [projMap, ← Functor.map_comp]
      congr 1
      refine SegalGamma.Hom.ext (funext fun j ↦ ?_)
      cases j using Fin.cases with
      | zero => simp [CategoryStruct.comp, SegalGamma.proj, fT, Ne.symm (Fin.succ_ne_zero i)]
      | succ j => simp [CategoryStruct.comp, SegalGamma.proj, fT]
    let φ := (Pi.lift (Fin.cases (fst _ _) fun i ↦ snd _ _ ≫ Pi.π L' i) :
      L 0 ⊗ ∏ᶜ L' ⟶ ∏ᶜ L)
    have : IsIso φ := isIso_pi_lift_cases L
    suffices h : PreservesColimitOf (C.diagram.map g) (φ ≫ d) by
      have := h.precomp_iso (inv φ)
      rwa [IsIso.inv_hom_id_assoc] at this
    have hp : ∀ j, AreEquivalentMaps ((φ ≫ d) ≫ C.projMap j) ((φ ≫ Pi.π L j) ≫ a j) := fun j ↦ by
      rw [Category.assoc, Category.assoc]
      exact (hd j).precomp φ
    obtain ⟨d', hd'⟩ := C.exists_proj_equivalent fun i : Fin n ↦ Pi.π L' i ≫ a i.succ
    obtain ⟨k', z', hk', hc'⟩ := exists_isColimitCylinder_of_factors hQ L' (fun i ↦ hL i.succ)
      (fun i ↦ a i.succ) (fun i ↦ ha i.succ) d' hd'
    have hg' := ih g' L' (fun i ↦ hL i.succ) (fun i ↦ a i.succ) (fun i ↦ ha i.succ) d' hd'
      k' z' hk' hc'
    have hA : ∀ {m : ℕ} (x : (C.diagram.obj (SegalGamma.mk m)) _⦋0⦌),
        IsColimitCylinder (const x : L 0 ⊗ Δ[1] ⟶ _) x := fun x ↦ hQ.const (hL 0) x
    have hQ' : Q (∏ᶜ L') := hQ.prod L' fun i ↦ hL i.succ
    have hT : AreEquivalentMaps ((φ ≫ d) ≫ C.diagram.map fT) (snd _ _ ≫ d') :=
      C.areEquivalentMaps_of_proj fun i ↦ by
        rw [Category.assoc (φ ≫ d), hfT, Category.assoc (snd _ _)]
        refine (hp i.succ).trans (AreEquivalentMaps.trans (.of_eq ?_)
          ((hd' i).symm.precomp (snd _ _)))
        simp [φ]
    have hforget : PreservesColimitOf (C.diagram.map fT ≫ C.diagram.map g') (φ ≫ d) := by
      refine PreservesColimitOf.comp
        (C.preservesColimitOf_of_proj fun i ↦ hfT i ▸ C.preservesColimitOf_proj _ _) ?_
      refine PreservesColimitOf.congr_diagram ?_ hT.symm
      refine PreservesColimitOf.of_isColimitCylinder (k := snd _ _ ▷ Δ[1] ≫ k')
        (by rw [ι₀_comp_assoc, hk']) (hc'.snd_whiskerRight fun x ↦ hA x) ?_
      rw [Category.assoc]
      exact hg'.snd_whiskerRight fun x ↦ hA x
    rcases hg : g.toFun 0 with _ | v
    · rw [show g = fT ≫ g' by
        refine SegalGamma.Hom.ext (funext fun j ↦ ?_)
        cases j using Fin.cases with
        | zero => simp [CategoryStruct.comp, fT, hg]
        | succ j => simp [CategoryStruct.comp, fT, g'], Functor.map_comp]
      exact hforget
    let h : SegalGamma.mk (n + 1) ⟶ SegalGamma.mk 2 :=
      ⟨Fin.cases (some 0) fun i ↦ (g.toFun i.succ).map fun _ ↦ 1⟩
    have h₀ : C.diagram.map h ≫ C.projMap 0 = C.projMap 0 := by
      rw [projMap, ← Functor.map_comp]
      congr 1
      refine SegalGamma.Hom.ext (funext fun j ↦ ?_)
      cases j using Fin.cases with
      | zero => simp [CategoryStruct.comp, SegalGamma.proj, h]
      | succ j =>
        cases hj : g.toFun j.succ <;>
          simp [CategoryStruct.comp, SegalGamma.proj, h, hj, Fin.succ_ne_zero j]
    have h₁ : C.diagram.map h ≫ C.projMap 1 = C.diagram.map fT ≫ C.diagram.map g' := by
      rw [projMap, ← Functor.map_comp, ← Functor.map_comp]
      congr 1
      refine SegalGamma.Hom.ext (funext fun j ↦ ?_)
      cases j using Fin.cases with
      | zero => simp [CategoryStruct.comp, SegalGamma.proj, h, fT]
      | succ j =>
        cases hj : g.toFun j.succ <;>
          simp [CategoryStruct.comp, SegalGamma.proj, h, fT, g', hj, Fin.fin_one_eq_zero]
    rw [show g = h ≫ (⟨fun _ ↦ some 0⟩ : SegalGamma.mk 2 ⟶ SegalGamma.mk 1) by
      refine SegalGamma.Hom.ext (funext fun j ↦ ?_)
      cases j using Fin.cases with
      | zero => simp [CategoryStruct.comp, h, hg, Fin.fin_one_eq_zero v]
      | succ j =>
        cases hj : g.toFun j.succ <;>
          simp [CategoryStruct.comp, h, hj, Fin.fin_one_eq_zero], Functor.map_comp]
    refine PreservesColimitOf.comp (C.preservesColimitOf_of_proj fun i ↦ ?_) ?_
    · fin_cases i
      · exact h₀ ▸ C.preservesColimitOf_proj _ _
      · exact h₁ ▸ hforget
    refine preservesColimitOf_tensor_of_pair hA (fun x ↦ hQ.const hQ' x)
      (hQ.tensor (hL 0)) (hQ.tensor hQ') (ha 0)
      ⟨k' ≫ C.diagram.map g', _, by rw [← Category.assoc, hk'], hg'⟩ ?_ ?_
    · rw [Category.assoc (φ ≫ d), h₀]
      refine (hp 0).trans (.of_eq ?_)
      simp [φ]
    · rw [Category.assoc (φ ≫ d), h₁, ← Category.assoc (φ ≫ d), ← Category.assoc (snd _ _)]
      exact hT.postcomp (C.diagram.map g')

/-- Every map of finite pointed sets keeps the colimits of diagrams given member by member. -/
theorem preservesColimitOf_map_of_factors (hQ : C.IsGoodShapes Q) {n : ℕ} {Y : SegalGamma}
    (g : SegalGamma.mk n ⟶ Y) (L : Fin n → SSet.{u}) (hL : ∀ i, Q (L i))
    (a : ∀ i, L i ⟶ C.underlying) (ha : ∀ i, ∃ k z, ι₀ ≫ k = a i ∧ IsColimitCylinder k z)
    (d : ∏ᶜ L ⟶ C.diagram.obj (SegalGamma.mk n))
    (hd : ∀ i, AreEquivalentMaps (d ≫ C.projMap i) (Pi.π L i ≫ a i)) :
    PreservesColimitOf (C.diagram.map g) d := by
  have := C.isQuasicategory
  obtain ⟨k, rfl⟩ : ∃ k, Y = SegalGamma.mk k := ⟨Y.card, rfl⟩
  refine C.preservesColimitOf_of_proj fun i ↦ ?_
  rw [projMap, ← Functor.map_comp]
  exact preservesColimitOf_map_one_of_factors hQ _ L hL a ha d hd

end Canon.SymmetricMonoidalQuasicategory
