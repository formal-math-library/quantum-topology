/-
Associativity and symmetry of external products.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ExternalProductSections
import Mathlib.CategoryTheory.Functor.Trifunctor

/-!
# Associativity and symmetry of external products

External products are associative and symmetric up to restriction along the reindexing
morphisms of products, naturally in all variables.

## Main definitions and results

* `AlgebraicGeometry.GradedRingDiagram.Map.prodAssoc`, `Map.swap`: the reindexing morphisms.
* `AlgebraicGeometry.GradedRingDiagram.externalProductAssoc`
* `AlgebraicGeometry.GradedRingDiagram.externalProductSwap`
-/

open CategoryTheory CategoryTheory.Linear TensorProduct DirectSum

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P Q S : Type} [Preorder P] [Preorder Q] [Preorder S] (X : GradedRingDiagram P)
  (Y : GradedRingDiagram Q) (Z : GradedRingDiagram S)

namespace Map

/-- The reindexing `(X × Y) × Z ⟶ X × (Y × Z)`. -/
def prodAssoc : Map ((X.prod Y).prod Z) (X.prod (Y.prod Z)) :=
  lift ((fst (X.prod Y) Z).comp (fst X Y))
    (lift ((fst (X.prod Y) Z).comp (snd X Y)) (snd (X.prod Y) Z))

theorem prodAssoc_app_tmul (U : (P × Q) × S) (a : X.ring U.1.1) (b : Y.ring U.1.2)
    (c : Z.ring U.2) :
    (prodAssoc X Y Z).app U (a ⊗ₜ[ℂ] (b ⊗ₜ[ℂ] c)) = (a ⊗ₜ[ℂ] b) ⊗ₜ[ℂ] c := by
  show ((a ⊗ₜ[ℂ] (1 : Y.ring U.1.2)) ⊗ₜ[ℂ] (1 : Z.ring U.2)) *
    ((((1 : X.ring U.1.1) ⊗ₜ[ℂ] b) ⊗ₜ[ℂ] (1 : Z.ring U.2)) *
      (((1 : X.ring U.1.1) ⊗ₜ[ℂ] (1 : Y.ring U.1.2)) ⊗ₜ[ℂ] c)) = _
  simp

theorem bijective_prodAssoc_app (U : (P × Q) × S) :
    Function.Bijective ((prodAssoc X Y Z).app U) := by
  let e := (Algebra.TensorProduct.assoc ℂ ℂ ℂ (X.ring U.1.1) (Y.ring U.1.2) (Z.ring U.2)).symm
  have h : ((prodAssoc X Y Z).app U).toLinearMap = e.toLinearMap :=
    TensorProduct.ext (LinearMap.ext fun a => TensorProduct.ext' fun b c =>
      prodAssoc_app_tmul X Y Z U a b c)
  exact (funext (LinearMap.congr_fun h) : ⇑((prodAssoc X Y Z).app U) = e) ▸ e.bijective

/-- The reindexing `X × Y ⟶ Y × X`. -/
def swap : Map (X.prod Y) (Y.prod X) :=
  lift (snd X Y) (fst X Y)

theorem swap_app_tmul (U : P × Q) (b : Y.ring U.2) (a : X.ring U.1) :
    (swap X Y).app U (b ⊗ₜ[ℂ] a) = a ⊗ₜ[ℂ] b := by
  show ((1 : X.ring U.1) ⊗ₜ[ℂ] b) * (a ⊗ₜ[ℂ] (1 : Y.ring U.2)) = _
  simp

theorem bijective_swap_app (U : P × Q) : Function.Bijective ((swap X Y).app U) := by
  let e := Algebra.TensorProduct.comm ℂ (Y.ring U.2) (X.ring U.1)
  have h : ∀ f, (swap X Y).app U f = e f := fun f => by
    induction f using TensorProduct.induction_on with
    | zero => exact (map_zero _).trans (map_zero e).symm
    | add f f' hf hf' =>
      exact (map_add _ f f').trans
        ((congrArg₂ (· + ·) hf hf').trans (map_add e f f').symm)
    | tmul b a => exact swap_app_tmul X Y U b a
  exact (funext h : ⇑((swap X Y).app U) = e) ▸ e.bijective

/-- The functor of opens and weights of `prodAssoc`. -/
abbrev prodAssocFunctor : ((X.prod Y).prod Z).Site ⥤ (X.prod (Y.prod Z)).Site :=
  (prodAssoc X Y Z).siteFunctor (bijective_prodAssoc_app X Y Z)

/-- The functor of opens and weights of `swap`. -/
abbrev swapFunctor : (X.prod Y).Site ⥤ (Y.prod X).Site :=
  (swap X Y).siteFunctor (bijective_swap_app X Y)

end Map

variable {X Y Z}

namespace External

variable (M : X.Modules) (N : Y.Modules) (L : Z.Modules)

/-- The sections of the two bracketings. -/
def assocSections (U : (P × Q) × S) :
    Tot (obj (obj M N) L) U ≃ₗ[ℂ] Tot (obj M (obj N L)) ((Map.prodAssoc X Y Z).base U) :=
  totEquivPairTot (obj M N) L U ≪≫ₗ
    TensorProduct.congr (totEquivPairTot M N U.1) (LinearEquiv.refl ℂ _) ≪≫ₗ
    TensorProduct.assoc ℂ _ _ _ ≪≫ₗ
    TensorProduct.congr (LinearEquiv.refl ℂ _) (totEquivPairTot N L (U.1.2, U.2)).symm ≪≫ₗ
    (totEquivPairTot M (obj N L) (U.1.1, (U.1.2, U.2))).symm

theorem assocSections_sectionTmul (U : (P × Q) × S) (x : Tot M U.1.1) (y : Tot N U.1.2)
    (w : Tot L U.2) :
    assocSections M N L U (sectionTmul (obj M N) L U (sectionTmul M N U.1 x y) w) =
      sectionTmul M (obj N L) (U.1.1, (U.1.2, U.2)) x
        (sectionTmul N L (U.1.2, U.2) y w) := by
  show (totEquivPairTot M (obj N L) (U.1.1, (U.1.2, U.2))).symm
    (TensorProduct.congr (LinearEquiv.refl ℂ _) (totEquivPairTot N L (U.1.2, U.2)).symm
      (TensorProduct.assoc ℂ _ _ _
        (TensorProduct.congr (totEquivPairTot M N U.1) (LinearEquiv.refl ℂ _)
          (totEquivPairTot (obj M N) L U
            (sectionTmul (obj M N) L U (sectionTmul M N U.1 x y) w))))) = _
  rw [totEquivPairTot_sectionTmul, TensorProduct.congr_tmul, totEquivPairTot_sectionTmul,
    LinearEquiv.refl_apply, TensorProduct.assoc_tmul, TensorProduct.congr_tmul,
    LinearEquiv.refl_apply]
  rfl

/-- Sections of a double external product are sums of double products of sections. -/
theorem sections₃_induction {U : (P × Q) × S} {motive : Tot (obj (obj M N) L) U → Prop}
    (htmul : ∀ x y w, motive (sectionTmul (obj M N) L U (sectionTmul M N U.1 x y) w))
    (hadd : ∀ t t', motive t → motive t' → motive (t + t')) (t : Tot (obj (obj M N) L) U) :
    motive t := by
  refine sections_induction (obj M N) L (fun s w => ?_) hadd t
  refine sections_induction M N (motive := fun s => motive (sectionTmul (obj M N) L U s w))
    (fun x y => htmul x y w) (fun s s' hs hs' => ?_) s
  rw [map_add, LinearMap.add_apply]
  exact hadd _ _ hs hs'

theorem assocSections_totOf_mem (U : (P × Q) × S) (d : ℤ)
    (z : (obj (obj M N) L).obj.obj (⟨U, d⟩ : ((X.prod Y).prod Z).Site)) :
    assocSections M N L U (totOf (obj (obj M N) L) U d z) ∈
      LinearMap.range (totOf (obj M (obj N L)) ((Map.prodAssoc X Y Z).base U) d) := by
  refine apply_totOf_mem (obj M N) L (assocSections M N L U).toLinearMap _
    (fun i c hic s w => ?_) z
  refine apply_totOf_mem M N ((assocSections M N L U).toLinearMap ∘ₗ
    (sectionTmul (obj M N) L U).flip (totOf L U.2 c w)) _ (fun a b hab x y => ?_) s
  show assocSections M N L U
    (sectionTmul (obj M N) L U (sectionTmul M N U.1 _ _) _) ∈ _
  rw [assocSections_sectionTmul]
  obtain ⟨v, hv⟩ := exists_sectionTmul_totOf N L (U := (U.1.2, U.2)) (rfl : b + c = b + c) y w
  rw [hv]
  obtain ⟨v', hv'⟩ := exists_sectionTmul_totOf M (obj N L) (U := (U.1.1, (U.1.2, U.2)))
    (show a + (b + c) = d by rw [← add_assoc, hab, hic]) x v
  exact ⟨v', hv'.symm⟩

theorem assocSections_smul (U : (P × Q) × S)
    (g : (X.prod (Y.prod Z)).ring ((Map.prodAssoc X Y Z).base U))
    (t : Tot (obj (obj M N) L) U) :
    assocSections M N L U ((Map.prodAssoc X Y Z).app U g • t) = g • assocSections M N L U t := by
  induction t using sections₃_induction M N L with
  | hadd t t' ht ht' => simp only [smul_add, map_add, ht, ht']
  | htmul x y w =>
    induction g using TensorProduct.induction_on with
    | zero =>
      erw [map_zero, zero_smul]
      exact (map_zero _).trans
        (zero_smul ((X.prod (Y.prod Z)).ring ((Map.prodAssoc X Y Z).base U)) _).symm
    | add g g' hg hg' =>
      erw [map_add, add_smul, add_smul, map_add]
      exact congrArg₂ (· + ·) hg hg'
    | tmul a g =>
      induction g using TensorProduct.induction_on with
      | zero =>
        erw [TensorProduct.tmul_zero, map_zero, zero_smul]
        exact (map_zero _).trans
          (zero_smul ((X.prod (Y.prod Z)).ring ((Map.prodAssoc X Y Z).base U)) _).symm
      | add g g' hg hg' =>
        erw [TensorProduct.tmul_add, map_add, add_smul, add_smul, map_add]
        exact congrArg₂ (· + ·) hg hg'
      | tmul b c =>
        change X.ring U.1.1 at a
        change Y.ring U.1.2 at b
        change Z.ring U.2 at c
        refine (congrArg (fun r => assocSections M N L U
          (r • sectionTmul (obj M N) L U (sectionTmul M N U.1 x y) w))
          (Map.prodAssoc_app_tmul X Y Z U a b c)).trans ?_
        refine (congrArg (assocSections M N L U) ((smul_sectionTmul (obj M N) L (U := U)
          (show (X.prod Y).ring U.1 from a ⊗ₜ[ℂ] b) c (sectionTmul M N U.1 x y) w).trans
          (congrArg (fun s => sectionTmul (obj M N) L U s (c • w))
            (smul_sectionTmul M N (U := U.1) a b x y)))).trans ?_
        refine (assocSections_sectionTmul M N L U (a • x) (b • y) (c • w)).trans ?_
        refine Eq.trans ?_ (congrArg
          (fun s : Tot (obj M (obj N L)) ((Map.prodAssoc X Y Z).base U) =>
            (show (X.prod (Y.prod Z)).ring ((Map.prodAssoc X Y Z).base U) from
              a ⊗ₜ[ℂ] (show (Y.prod Z).ring (U.1.2, U.2) from b ⊗ₜ[ℂ] c)) • s)
          (assocSections_sectionTmul M N L U x y w)).symm
        refine Eq.trans ?_ (smul_sectionTmul M (obj N L) (U := (U.1.1, (U.1.2, U.2)))
          a (show (Y.prod Z).ring (U.1.2, U.2) from b ⊗ₜ[ℂ] c) x
          (sectionTmul N L (U.1.2, U.2) y w)).symm
        exact congrArg (sectionTmul M (obj N L) (U.1.1, (U.1.2, U.2)) (a • x))
          (smul_sectionTmul N L (U := (U.1.2, U.2)) b c y w).symm

theorem assocSections_totRes {U V : (P × Q) × S} (h : U ≤ V) (t : Tot (obj (obj M N) L) U) :
    assocSections M N L V (totRes (obj (obj M N) L) h t) =
      totRes (obj M (obj N L)) ((Map.prodAssoc X Y Z).base_monotone h)
        (assocSections M N L U t) := by
  induction t using sections₃_induction M N L with
  | hadd t t' ht ht' => simp only [map_add, ht, ht']
  | htmul x y w =>
    refine (congrArg (assocSections M N L V) ((totRes_sectionTmul (obj M N) L h
      (sectionTmul M N U.1 x y) w).trans (congrArg
        (fun s => sectionTmul (obj M N) L V s (totRes L h.2 w))
        (totRes_sectionTmul M N h.1 x y)))).trans ?_
    refine (assocSections_sectionTmul M N L V _ _ _).trans ?_
    refine Eq.trans ?_ (congrArg (totRes (obj M (obj N L)) ((Map.prodAssoc X Y Z).base_monotone h))
      (assocSections_sectionTmul M N L U x y w)).symm
    refine Eq.trans ?_ (totRes_sectionTmul M (obj N L) (U := (U.1.1, (U.1.2, U.2)))
      (V := (V.1.1, (V.1.2, V.2))) ((Map.prodAssoc X Y Z).base_monotone h) x
      (sectionTmul N L (U.1.2, U.2) y w)).symm
    exact congrArg (sectionTmul M (obj N L) (V.1.1, (V.1.2, V.2)) _)
      (totRes_sectionTmul N L (U := (U.1.2, U.2)) (V := (V.1.2, V.2)) ⟨h.1.2, h.2⟩ y w).symm

variable {M N L} {M' : X.Modules} {N' : Y.Modules} {L' : Z.Modules}

theorem assocSections_map (φ : M ⟶ M') (ψ : N ⟶ N') (χ : L ⟶ L') (U : (P × Q) × S)
    (t : Tot (obj (obj M N) L) U) :
    assocSections M' N' L' U (totMapLin U (map (map φ ψ) χ) t) =
      totMapLin ((Map.prodAssoc X Y Z).base U) (map φ (map ψ χ)) (assocSections M N L U t) := by
  induction t using sections₃_induction M N L with
  | hadd t t' ht ht' => simp only [map_add, ht, ht']
  | htmul x y w =>
    refine (congrArg (assocSections M' N' L' U) ((totMapLin_map_sectionTmul (map φ ψ) χ U
      (sectionTmul M N U.1 x y) w).trans (congrArg
        (fun s => sectionTmul (obj M' N') L' U s (totMapLin U.2 χ w))
        (totMapLin_map_sectionTmul φ ψ U.1 x y)))).trans ?_
    refine (assocSections_sectionTmul M' N' L' U _ _ _).trans ?_
    refine Eq.trans ?_ (congrArg (totMapLin ((Map.prodAssoc X Y Z).base U) (map φ (map ψ χ)))
      (assocSections_sectionTmul M N L U x y w)).symm
    refine Eq.trans ?_ (totMapLin_map_sectionTmul φ (map ψ χ) (U.1.1, (U.1.2, U.2)) x
      (sectionTmul N L (U.1.2, U.2) y w)).symm
    exact congrArg (sectionTmul M' (obj N' L') (U.1.1, (U.1.2, U.2)) _)
      (totMapLin_map_sectionTmul ψ χ (U.1.2, U.2) y w).symm

variable (M N L)

/-- **The external product of modules is associative.** -/
def assocIso : obj (obj M N) L ≅
    (RightModule.restrict (k := ℂ) (Map.prodAssocFunctor X Y Z)).obj (obj M (obj N L)) :=
  restrictIsoOfSections (Map.prodAssoc X Y Z) (Map.bijective_prodAssoc_app X Y Z)
    (assocSections M N L) (assocSections_totOf_mem M N L) (assocSections_smul M N L)
    (assocSections_totRes M N L)

variable {M N L} in
theorem assocIso_naturality (φ : M ⟶ M') (ψ : N ⟶ N') (χ : L ⟶ L') :
    map (map φ ψ) χ ≫ (assocIso M' N' L').hom =
      (assocIso M N L).hom ≫
        (RightModule.restrict (k := ℂ) (Map.prodAssocFunctor X Y Z)).map (map φ (map ψ χ)) :=
  restrictIsoOfSections_naturality _ _ _ _ _ _ _ _ _ _ _ _ (assocSections_map φ ψ χ)

/-- The sections of the two orders of the factors. -/
def swapSections (U : P × Q) : Tot (obj M N) U ≃ₗ[ℂ] Tot (obj N M) ((Map.swap X Y).base U) :=
  totEquivPairTot M N U ≪≫ₗ TensorProduct.comm ℂ _ _ ≪≫ₗ
    (totEquivPairTot N M (U.2, U.1)).symm

theorem swapSections_sectionTmul (U : P × Q) (x : Tot M U.1) (y : Tot N U.2) :
    swapSections M N U (sectionTmul M N U x y) = sectionTmul N M (U.2, U.1) y x := by
  show (totEquivPairTot N M (U.2, U.1)).symm
    (TensorProduct.comm ℂ _ _ (totEquivPairTot M N U (sectionTmul M N U x y))) = _
  rw [totEquivPairTot_sectionTmul, TensorProduct.comm_tmul]
  rfl

theorem swapSections_totOf_mem (U : P × Q) (d : ℤ)
    (z : (obj M N).obj.obj (⟨U, d⟩ : (X.prod Y).Site)) :
    swapSections M N U (totOf (obj M N) U d z) ∈
      LinearMap.range (totOf (obj N M) ((Map.swap X Y).base U) d) := by
  refine apply_totOf_mem M N (swapSections M N U).toLinearMap _ (fun i j hij x y => ?_) z
  show swapSections M N U _ ∈ _
  rw [swapSections_sectionTmul]
  obtain ⟨v, hv⟩ := exists_sectionTmul_totOf N M (U := (U.2, U.1))
    (show j + i = d by rw [add_comm, hij]) y x
  exact ⟨v, hv.symm⟩

theorem swapSections_smul (U : P × Q) (g : (Y.prod X).ring ((Map.swap X Y).base U))
    (t : Tot (obj M N) U) :
    swapSections M N U ((Map.swap X Y).app U g • t) = g • swapSections M N U t := by
  induction t using sections_induction M N with
  | hadd t t' ht ht' => simp only [smul_add, map_add, ht, ht']
  | htmul x y =>
    induction g using TensorProduct.induction_on with
    | zero =>
      erw [map_zero, zero_smul]
      exact (map_zero _).trans (zero_smul ((Y.prod X).ring ((Map.swap X Y).base U)) _).symm
    | add g g' hg hg' =>
      erw [map_add, add_smul, add_smul, map_add]
      exact congrArg₂ (· + ·) hg hg'
    | tmul b a =>
      change Y.ring U.2 at b
      change X.ring U.1 at a
      refine (congrArg (fun r => swapSections M N U (r • sectionTmul M N U x y))
        (Map.swap_app_tmul X Y U b a)).trans ?_
      refine (congrArg (swapSections M N U) (smul_sectionTmul M N (U := U) a b x y)).trans ?_
      refine (swapSections_sectionTmul M N U (a • x) (b • y)).trans ?_
      refine Eq.trans ?_ (congrArg
        (fun s : Tot (obj N M) ((Map.swap X Y).base U) =>
          (show (Y.prod X).ring ((Map.swap X Y).base U) from b ⊗ₜ[ℂ] a) • s)
        (swapSections_sectionTmul M N U x y)).symm
      exact (smul_sectionTmul N M (U := (U.2, U.1)) b a y x).symm

theorem swapSections_totRes {U V : P × Q} (h : U ≤ V) (t : Tot (obj M N) U) :
    swapSections M N V (totRes (obj M N) h t) =
      totRes (obj N M) ((Map.swap X Y).base_monotone h) (swapSections M N U t) := by
  induction t using sections_induction M N with
  | hadd t t' ht ht' => simp only [map_add, ht, ht']
  | htmul x y =>
    refine (congrArg (swapSections M N V) (totRes_sectionTmul M N h x y)).trans ?_
    refine (swapSections_sectionTmul M N V _ _).trans ?_
    refine Eq.trans ?_ (congrArg (totRes (obj N M) ((Map.swap X Y).base_monotone h))
      (swapSections_sectionTmul M N U x y)).symm
    exact (totRes_sectionTmul N M (U := (U.2, U.1)) (V := (V.2, V.1)) ⟨h.2, h.1⟩ y x).symm

variable {M N} in
theorem swapSections_map (φ : M ⟶ M') (ψ : N ⟶ N') (U : P × Q) (t : Tot (obj M N) U) :
    swapSections M' N' U (totMapLin U (map φ ψ) t) =
      totMapLin ((Map.swap X Y).base U) (map ψ φ) (swapSections M N U t) := by
  induction t using sections_induction M N with
  | hadd t t' ht ht' => simp only [map_add, ht, ht']
  | htmul x y =>
    refine (congrArg (swapSections M' N' U) (totMapLin_map_sectionTmul φ ψ U x y)).trans ?_
    refine (swapSections_sectionTmul M' N' U _ _).trans ?_
    refine Eq.trans ?_ (congrArg (totMapLin ((Map.swap X Y).base U) (map ψ φ))
      (swapSections_sectionTmul M N U x y)).symm
    exact (totMapLin_map_sectionTmul ψ φ (U.2, U.1) y x).symm

/-- **The external product of modules is symmetric.** -/
def swapIso : obj M N ≅
    (RightModule.restrict (k := ℂ) (Map.swapFunctor X Y)).obj (obj N M) :=
  restrictIsoOfSections (Map.swap X Y) (Map.bijective_swap_app X Y)
    (swapSections M N) (swapSections_totOf_mem M N) (swapSections_smul M N)
    (swapSections_totRes M N)

variable {M N} in
theorem swapIso_naturality (φ : M ⟶ M') (ψ : N ⟶ N') :
    map φ ψ ≫ (swapIso M' N').hom =
      (swapIso M N).hom ≫
        (RightModule.restrict (k := ℂ) (Map.swapFunctor X Y)).map (map ψ φ) :=
  restrictIsoOfSections_naturality _ _ _ _ _ _ _ _ _ _ _ _ (swapSections_map φ ψ)

theorem map_id : map (𝟙 M) (𝟙 N) = 𝟙 (obj M N) :=
  ((externalProduct X Y).obj M).map_id N

end External

open External

variable (X Y Z)

/-- **External products are associative**, naturally in the three variables. -/
def externalProductAssoc :
    bifunctorComp₁₂ (externalProduct X Y) (externalProduct (X.prod Y) Z) ≅
      bifunctorComp₂₃ (externalProduct X (Y.prod Z) ⋙
        (Functor.whiskeringRight _ _ _).obj
          (RightModule.restrict (k := ℂ) (Map.prodAssocFunctor X Y Z)))
        (externalProduct Y Z) :=
  NatIso.ofComponents (fun M => NatIso.ofComponents (fun N => NatIso.ofComponents
    (fun L => assocIso M N L)
    (fun {L L'} χ => by
      show map (𝟙 (obj M N)) χ ≫ _ = _
      rw [← External.map_id M N]
      exact assocIso_naturality (𝟙 M) (𝟙 N) χ))
    (fun {N N'} ψ => NatTrans.ext <| funext fun L => by
      show map (map (𝟙 M) ψ) (𝟙 L) ≫ (assocIso M N' L).hom = _
      exact assocIso_naturality (𝟙 M) ψ (𝟙 L)))
    (fun {M M'} φ => NatTrans.ext <| funext fun N => NatTrans.ext <| funext fun L => by
      show map (map φ (𝟙 N)) (𝟙 L) ≫ (assocIso M' N L).hom = (assocIso M N L).hom ≫
        (RightModule.restrict (k := ℂ) (Map.prodAssocFunctor X Y Z)).map
          (map φ (𝟙 (obj N L)))
      rw [← External.map_id N L]
      exact assocIso_naturality φ (𝟙 N) (𝟙 L))

/-- **External products are symmetric**, naturally in both variables. -/
def externalProductSwap :
    externalProduct X Y ≅ (externalProduct Y X).flip ⋙
      (Functor.whiskeringRight _ _ _).obj
        (RightModule.restrict (k := ℂ) (Map.swapFunctor X Y)) :=
  NatIso.ofComponents (fun M => NatIso.ofComponents (fun N => swapIso M N)
    (fun ψ => swapIso_naturality (𝟙 M) ψ))
    (fun φ => NatTrans.ext <| funext fun N => swapIso_naturality φ (𝟙 N))

end AlgebraicGeometry.GradedRingDiagram

end
