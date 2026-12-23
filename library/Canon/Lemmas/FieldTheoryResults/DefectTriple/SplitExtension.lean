/-
Sections over all families extended from the split ones and the algebra ones.
-/
import Canon.Lemmas.InfinityCat.CoCartesianTransportRel
import Canon.Lemmas.InfinityCat.Descent.EdgeModels
import Canon.Lemmas.InfinityCat.FreeSections.PointStage
import Canon.Lemmas.InfinityCat.LocalizationExistence
import Canon.Lemmas.FieldTheoryResults.DefectTriple.AlgebraFamilies
import Canon.Lemmas.FieldTheoryResults.DefectTriple.SplitCoCartesian
import Canon.Lemmas.FieldTheoryResults.DefectTriple.TrackHorn
import Canon.Lemmas.FieldTheoryResults.DefectTriple.TransportInvertible

/-!
# Extension from split families

Putting the points of a family back into their members is a coCartesian morphism from its
splitting.  So functors of two variables are determined by their values at the split families, also
with their values at the families of algebra colours given: transport along these morphisms
extends them (Lurie, *Higher algebra*, 2.2.4.9).

## Main results

* `FieldTheoryResults.DefectTriple.splitPart`, `FieldTheoryResults.DefectTriple.regroupTracks`.
* `FieldTheoryResults.DefectTriple.exists_extension_splitPart`: the extension.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat ChainFactorization
open SSet.Truncated (HomotopyCategory)
open InfinityCat.LocalizationExistence (pairEdge pairCompStruct homMk_square)

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable (E : SSet.{u})

/-- The pairs of which the family is split or has no module colour. -/
def splitPart : (nerve ModuleFamily.{u} ⊗ E).Subcomplex :=
  (Subcomplex.range (nerveMap splitInclusion.{u}) ⊔
    Subcomplex.range (nerveMap algebraInclusion.{u})).preimage (fst _ _)

/-- Regrouping, as a homotopy on the pairs, from the splitting to the identity. -/
def regroupTracks : Δ[1] ⊗ (nerve ModuleFamily.{u} ⊗ E) ⟶ nerve ModuleFamily.{u} ⊗ E :=
  lift (lift (snd _ _ ≫ fst _ _) (fst _ _) ≫ HigherCat.nerveHomotopyMap splitCounit)
    (snd _ _ ≫ snd _ _)

/-- The tracks start at the splitting. -/
theorem endIncl_zero_regroupTracks :
    endIncl 0 _ ≫ regroupTracks E = nerveMap (split ⋙ splitInclusion) ▷ E := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ (by simp [regroupTracks])
  rw [Category.assoc, regroupTracks, lift_fst, whiskerRight_fst, ← Category.assoc]
  have e : endIncl 0 (nerve ModuleFamily.{u} ⊗ E) ≫ lift (snd _ _ ≫ fst _ _) (fst _ _) =
      fst _ _ ≫ SSet.ι₀ := CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [comp_const])
  rw [e, Category.assoc, HigherCat.nerveHomotopyMap_ι₀]

/-- The tracks end at the identity. -/
theorem endIncl_one_regroupTracks : endIncl 1 _ ≫ regroupTracks E = 𝟙 _ := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ (by simp [regroupTracks])
  rw [Category.assoc, regroupTracks, lift_fst, Category.id_comp, ← Category.assoc]
  have e : endIncl 1 (nerve ModuleFamily.{u} ⊗ E) ≫ lift (snd _ _ ≫ fst _ _) (fst _ _) =
      fst _ _ ≫ SSet.ι₁ := CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [comp_const])
  rw [e, Category.assoc, HigherCat.nerveHomotopyMap_ι₁]
  exact Category.comp_id _

/-- A chain of families in a full subcategory is a chain of that subcategory. -/
theorem mem_range_nerveMap_ι {P : ObjectProperty ModuleFamily.{u}} {d : SimplexCategoryᵒᵖ}
    (x : (nerve ModuleFamily.{u}).obj d)
    (hx : ∀ i, P ((x : ComposableArrows ModuleFamily.{u} d.unop.len).obj i)) :
    x ∈ (Subcomplex.range (nerveMap P.ι)).obj d :=
  ⟨ObjectProperty.lift P x hx, rfl⟩

/-- Splitting lands in the split families. -/
theorem range_endIncl_zero_regroupTracks_le :
    Subcomplex.range (endIncl 0 _ ≫ regroupTracks E) ≤ splitPart E := by
  rw [endIncl_zero_regroupTracks]
  rintro d _ ⟨⟨x, e⟩, rfl⟩
  exact Or.inl (mem_range_nerveMap_ι _ fun i => (split.obj _).property)

/-- The tracks keep the split families and the families of algebra colours. -/
theorem range_regroupTracks_le :
    Subcomplex.range ((Δ[1] : SSet.{u}) ◁ (splitPart E).ι ≫ regroupTracks E) ≤ splitPart E := by
  rintro d _ ⟨⟨t, ⟨⟨x, e⟩, hx⟩⟩, rfl⟩
  have key : ∀ (P : ObjectProperty ModuleFamily.{u}),
      (∀ X, P X → P (splitObj X).obj) → x ∈ (Subcomplex.range (nerveMap P.ι)).obj d →
      ((lift (lift (snd _ _ ≫ fst _ _) (fst _ _) ≫ HigherCat.nerveHomotopyMap splitCounit)
        (snd _ _ ≫ snd _ _) : Δ[1] ⊗ (nerve ModuleFamily.{u} ⊗ E) ⟶ _).app d (t, (x, e))).1 ∈
          (Subcomplex.range (nerveMap P.ι)).obj d := by
    rintro P hP ⟨y, rfl⟩
    refine mem_range_nerveMap_ι _ fun i => ?_
    have hy : P (((y : ComposableArrows P.FullSubcategory d.unop.len).obj i).obj) :=
      ((y : ComposableArrows P.FullSubcategory d.unop.len).obj i).property
    change P ((HigherCat.natTransCylinder splitCounit.{u}).obj (SSet.stdSimplex.asOrderHom t i,
      ((y : ComposableArrows P.FullSubcategory d.unop.len).obj i).obj))
    generalize SSet.stdSimplex.asOrderHom t i = s
    fin_cases s
    · exact hP _ hy
    · exact hy
  rcases hx with hx | hx
  · exact Or.inl (key isSplit (fun X _ => (splitObj X).property) hx)
  · exact Or.inr (key hasNoModulePoint (fun X hX => hX) hx)

variable {E}

/-- The track at a vertex. -/
theorem cylinderEdge_regroupTracks (k : (nerve ModuleFamily.{u} ⊗ E) _⦋0⦌) :
    cylinderEdge (regroupTracks E) k =
      (ComposableArrows.mk₁ (splitCounit.app (nerveEquiv k.1)), E.σ 0 k.2) := by
  refine Prod.ext ?_ ?_
  · change (fst (nerve ModuleFamily.{u}) E).app _ (cylinderEdge (regroupTracks E) k) = _
    rw [← cylinderEdge_comp, regroupTracks, lift_fst, cylinderEdge, ← Category.assoc]
    refine Eq.trans ?_ (InfinityCat.FreeSections.yonedaEquiv_lift_nerveHomotopyMap
      splitCounit.{u} (nerveEquiv k.1))
    refine congrArg (fun f => SSet.yonedaEquiv (f ≫ HigherCat.nerveHomotopyMap splitCounit)) ?_
    exact CartesianMonoidalCategory.hom_ext _ _
      (by
        simp [const_comp]
        exact congrArg SSet.const (nerveEquiv.symm_apply_apply k.1).symm) (by simp)
  · change (snd (nerve ModuleFamily.{u}) E).app _ (cylinderEdge (regroupTracks E) k) = _
    rw [← cylinderEdge_comp, regroupTracks, lift_snd, cylinderEdge, lift_snd_assoc, const_comp]
    exact SSet.yonedaEquiv_const_one _

variable {V : SSet.{u}} {p : E ⟶ NFin.{u}} {q : V ⟶ NFin.{u}}

/-- A map of pairs is symmetric monoidal in both variables as soon as it is so along regrouping
and on the split families. -/
theorem isCoCartesianEdge_of_split [Quasicategory E] [Quasicategory V]
    (hp : InnerFibration p) (hq : InnerFibration q)
    (F : nerve ModuleFamily.{u} ⊗ E ⟶ V)
    (htrack : ∀ (X : ModuleFamily.{u}) (e : E _⦋0⦌),
      IsCoCartesianEdge q (F.app _ (ComposableArrows.mk₁ (splitCounit.app X), E.σ 0 e)))
    (hsplit : ∀ {X Y : SplitFamily.{u}} (f : X ⟶ Y) (e' : E _⦋1⦌),
      IsCoCartesianEdge moduleEnvelope (ComposableArrows.mk₁ f.hom) → IsCoCartesianEdge p e' →
        IsCoCartesianEdge q (F.app _ (ComposableArrows.mk₁ f.hom, e')))
    (e : (nerve ModuleFamily.{u}) _⦋1⦌) (e' : E _⦋1⦌) (he : IsCoCartesianEdge moduleEnvelope e)
    (he' : IsCoCartesianEdge p e') : IsCoCartesianEdge q (F.app _ (e, e')) := by
  obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  let c : ∀ Z : ModuleFamily.{u}, Edge (X := nerve ModuleFamily.{u}) (nerveEquiv.symm (split.obj Z).obj) (nerveEquiv.symm Z) :=
    fun Z => nerve.edgeMk (splitCounit.app Z)
  let ee : Edge (E.δ 1 e') (E.δ 0 e') := Edge.mk' e'
  -- the morphism of the operad
  have h₂ : ∀ Z : ModuleFamily.{u},
      IsCoCartesianEdge q ((pairEdge (Edge.id (nerveEquiv.symm Z)) ee).map F).edge := fun Z => by
    have hsq := homMk_square F (c Z) ee
    have hl : IsCoCartesianEdge q
        ((pairEdge (Edge.id (nerveEquiv.symm (split.obj Z).obj)) ee).map F).edge := by
      have hi : IsCoCartesianEdge moduleEnvelope (ComposableArrows.mk₁ (𝟙 (split.obj Z).obj)) :=
        ModuleFamily.isCoCartesianEdge_of_fibre_singleton _ (fun i => i) fun _ => rfl
      refine (congrArg (fun z => IsCoCartesianEdge q (F.app _ (z, e'))) ?_).mpr
        (hsplit (𝟙 (split.obj Z)) e' hi he')
      exact (congrArg Edge.edge (nerve.edgeMk_id (split.obj Z).obj)).symm
    obtain ⟨k, hk⟩ := TwoCells.exists_homMk_eq
      (HomotopyCategory.homMk ((pairEdge (Edge.id (nerveEquiv.symm (split.obj Z).obj)) ee).map
          F).toTruncated ≫
        HomotopyCategory.homMk ((pairEdge (c Z) (Edge.id (E.δ 0 e'))).map F).toTruncated)
    exact isCoCartesianEdge_of_comp_left hq (k := k) (hsq.trans hk.symm) (htrack Z _)
      (IsCoCartesianEdge.comp_of_homMk_eq hq hk.symm hl (htrack Z _))
  -- the morphism of families
  have h₁ : IsCoCartesianEdge q
      ((pairEdge (nerve.edgeMk f) (Edge.id (E.δ 1 e'))).map F).edge := by
    obtain ⟨t₁⟩ := (nerve.nonempty_compStruct_iff (splitCounit.app X) f
      (splitCounit.app X ≫ f)).2 rfl
    obtain ⟨t₂⟩ := (nerve.nonempty_compStruct_iff (split.map f).hom (splitCounit.app Y)
      (splitCounit.app X ≫ f)).2 (splitCounit.naturality f)
    let d := Edge.CompStruct.idComp (Edge.id (E.δ 1 e'))
    have hsq := (HomotopyCategory.homMk_comp_homMk
      ((pairCompStruct t₁ d).map F).toTruncated).trans
        (HomotopyCategory.homMk_comp_homMk ((pairCompStruct t₂ d).map F).toTruncated).symm
    obtain ⟨k, hk⟩ := TwoCells.exists_homMk_eq
      (HomotopyCategory.homMk
          ((pairEdge (nerve.edgeMk (split.map f).hom) (Edge.id (E.δ 1 e'))).map F).toTruncated ≫
        HomotopyCategory.homMk ((pairEdge (c Y) (Edge.id (E.δ 1 e'))).map F).toTruncated)
    exact isCoCartesianEdge_of_comp_left hq (k := k) (hsq.trans hk.symm) (htrack X _)
      (IsCoCartesianEdge.comp_of_homMk_eq hq hk.symm
        (hsplit (split.map f) _ (isCoCartesianEdge_split_map f he) (isCoCartesianEdge_σ hp _))
        (htrack Y _))
  let pc := (pairCompStruct (Edge.CompStruct.compId (nerve.edgeMk f))
    (Edge.CompStruct.idComp ee)).map F
  exact IsCoCartesianEdge.comp_of_homMk_eq hq (k := (pairEdge (nerve.edgeMk f) ee).map F)
    (HomotopyCategory.homMk_comp_homMk pc.toTruncated) h₁
    (h₂ Y)

/-- The value of a family at a parameter. -/
theorem exists_slice {A B T W : SSet.{u}} (L : (A ⊗ B) ⊗ T ⟶ W) (b : T _⦋0⦌) :
    ∃ F : A ⊗ B ⟶ W, ∀ (z : A _⦋1⦌) (z' : B _⦋1⦌),
      F.app (op ⦋1⦌) (z, z') = L.app (op ⦋1⦌) ((z, z'), T.σ 0 b) :=
  ⟨lift (𝟙 _) (SSet.const b) ≫ L, fun z z' => congrArg (L.app _) (Prod.ext rfl
    (const_app_one (A := (A ⊗ B : SSet.{u})) b (z, z')))⟩

/-- A transport with coCartesian components whose start is coCartesian on regrouping is so at its
end. -/
theorem isCoCartesianEdge_transport_regroup [Quasicategory V] (hq : InnerFibration q)
    (G : Δ[1] ⊗ nerve ModuleFamily.{u} ⟶ V)
    (hle : ∀ Z, IsCoCartesianEdge q (cylinderEdge G Z))
    (h₀ : ∀ X, IsCoCartesianEdge q
      ((endIncl 0 _ ≫ G).app _ (ComposableArrows.mk₁ (splitCounit.app X))))
    (X : ModuleFamily.{u}) :
    IsCoCartesianEdge q ((endIncl 1 _ ≫ G).app _ (ComposableArrows.mk₁ (splitCounit.app X))) := by
  let v : Fin 2 → (Δ[1] : SSet.{u}) _⦋0⦌ := fun i => stdSimplex.obj₀Equiv.symm i
  let arr : Edge (v 0) (v 1) := Edge.mk (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))
    (stdSimplex.obj₀Equiv.injective rfl) (stdSimplex.obj₀Equiv.injective rfl)
  let c : Edge (X := nerve ModuleFamily.{u}) (nerveEquiv.symm (split.obj X).obj)
      (nerveEquiv.symm X) := nerve.edgeMk (splitCounit.app X)
  have hend : ∀ (i : Fin 2),
      ((pairEdge (Edge.id (v i)) c).map G).edge =
        (endIncl i _ ≫ G).app (op ⦋1⦌) (ComposableArrows.mk₁ (splitCounit.app X)) := fun i =>
    congrArg (fun a => G.app (op ⦋1⦌) (a, ComposableArrows.mk₁ (splitCounit.app X)))
      (const_app_one (A := nerve ModuleFamily.{u}) (v i)
        (ComposableArrows.mk₁ (splitCounit.app X))).symm
  have hrow : ∀ Z : ModuleFamily.{u},
      IsCoCartesianEdge q ((pairEdge arr (Edge.id (nerveEquiv.symm Z))).map G).edge := fun Z =>
    (congrArg (IsCoCartesianEdge q) (cylinderEdge_eq_app G (nerveEquiv.symm Z))).mp (hle _)
  have hl : IsCoCartesianEdge q ((pairEdge (Edge.id (v 0)) c).map G).edge := (hend 0).symm ▸ h₀ X
  obtain ⟨k, hk⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk ((pairEdge (Edge.id (v 0)) c).map G).toTruncated ≫
      HomotopyCategory.homMk ((pairEdge arr (Edge.id (nerveEquiv.symm X))).map G).toTruncated)
  exact hend 1 ▸ isCoCartesianEdge_of_comp_left hq (k := k)
    ((homMk_square G arr c).trans hk.symm) (hrow _)
    (IsCoCartesianEdge.comp_of_homMk_eq hq hk.symm hl (hrow X))

variable (p) in
/-- **Extension from the split part.**  A family of functors of two variables given on the split
part and over a part of the parameters extends to all families, with symmetric monoidal values. -/
theorem exists_extension_splitPart [Quasicategory E] [Quasicategory V]
    (hp : InnerFibration p) (hq : IsCoCartesianFibration q) {T : SSet.{u}} (T' : T.Subcomplex)
    (S : ((splitPart E).unionProd T' : SSet.{u}) ⟶ V)
    (hS : S ≫ q = ((splitPart E).unionProd T').ι ≫ fst _ _ ≫ smashProj moduleEnvelope p)
    (hcond : ∀ (b : T _⦋0⦌) (e : (nerve ModuleFamily.{u}) _⦋1⦌) (e' : E _⦋1⦌)
      (h : ((e, e'), T.σ 0 b) ∈ ((splitPart E).unionProd T').obj (op ⦋1⦌)),
      IsCoCartesianEdge moduleEnvelope e → IsCoCartesianEdge p e' →
        IsCoCartesianEdge q (S.app _ ⟨_, h⟩)) :
    ∃ L : (nerve ModuleFamily.{u} ⊗ E) ⊗ T ⟶ V, ((splitPart E).unionProd T').ι ≫ L = S ∧
      L ≫ q = fst _ _ ≫ smashProj moduleEnvelope p ∧
      ∀ (b : T _⦋0⦌) (e : (nerve ModuleFamily.{u}) _⦋1⦌) (e' : E _⦋1⦌),
        IsCoCartesianEdge moduleEnvelope e → IsCoCartesianEdge p e' →
          IsCoCartesianEdge q (L.app _ ((e, e'), T.σ 0 b)) := by
  let D := (splitPart E).unionProd T'
  let H : Δ[1] ⊗ ((nerve ModuleFamily.{u} ⊗ E) ⊗ T) ⟶ (nerve ModuleFamily.{u} ⊗ E) ⊗ T :=
    lift ((Δ[1] : SSet.{u}) ◁ fst _ T ≫ regroupTracks E) (snd _ _ ≫ snd _ _)
  let HD : Δ[1] ⊗ (D : SSet.{u}) ⟶ (D : SSet.{u}) :=
    Subcomplex.lift _ (range_track_le (regroupTracks E) (splitPart E) (range_regroupTracks_le E) T')
  have hHD : HD ≫ D.ι = (Δ[1] : SSet.{u}) ◁ D.ι ≫ H := Subcomplex.lift_ι _ _
  let r : (nerve ModuleFamily.{u} ⊗ E) ⊗ T ⟶ (D : SSet.{u}) :=
    Subcomplex.lift ((endIncl 0 _ ≫ regroupTracks E) ▷ T) (by
      rintro d _ ⟨a, rfl⟩
      exact (Subcomplex.mem_unionProd_iff _ _ _).2
        (Or.inr (range_endIncl_zero_regroupTracks_le E _ ⟨a.1, rfl⟩)))
  have hr : r ≫ D.ι = (endIncl 0 _ ≫ regroupTracks E) ▷ T := Subcomplex.lift_ι _ _
  have hH : ∀ i : Fin 2, endIncl i _ ≫ H = (endIncl i _ ≫ regroupTracks E) ▷ T := fun i => by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ (by simp [H])
    rw [whiskerRight_fst, Category.assoc, lift_fst, ← endIncl_naturality_assoc]
  have hH₁ : endIncl 1 _ ≫ H = 𝟙 _ := by
    rw [hH, endIncl_one_regroupTracks]
    exact MonoidalCategory.id_whiskerRight _ _
  have hHD₀ : endIncl 0 _ ≫ HD = D.ι ≫ r := by
    rw [← cancel_mono D.ι, Category.assoc, hHD, ← endIncl_naturality_assoc, hH, Category.assoc, hr]
  have hHD₁ : endIncl 1 _ ≫ HD = 𝟙 _ := by
    rw [← cancel_mono D.ι, Category.assoc, hHD, ← endIncl_naturality_assoc, hH₁, Category.comp_id,
      Category.id_comp]
  obtain ⟨l, hlq, hlD, hl₀, hle⟩ := hq.exists_transport_of_mono D.ι (r ≫ S)
    (H ≫ fst _ _ ≫ smashProj moduleEnvelope p) (HD ≫ S)
    (by
      rw [Category.assoc, hS, reassoc_of% hr, ← Category.assoc (lift _ _)]
      exact congrArg (· ≫ _) (hH 0))
    (by rw [Category.assoc, hS, reassoc_of% hHD])
    (by rw [← Category.assoc, ← Category.assoc D.ι]; exact congrArg (· ≫ S) hHD₀)
    (fun a => by
      obtain ⟨⟨⟨x, e⟩, b⟩, ha⟩ := a
      have hval : (HD.app _ (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})),
          (D : SSet.{u}).σ 0 ⟨((x, e), b), ha⟩)).1 =
          ((ComposableArrows.mk₁ (splitCounit.app (nerveEquiv x)), E.σ 0 e), T.σ 0 b) := by
        refine Eq.trans (ConcreteCategory.congr_hom (NatTrans.congr_app hHD _) _) ?_
        exact Prod.ext (((cylinderEdge_eq_app _ _).symm).trans (cylinderEdge_regroupTracks (x, e)))
          rfl
      have hm := (HD.app _ (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})),
        (D : SSet.{u}).σ 0 ⟨((x, e), b), ha⟩)).2
      rw [hval] at hm
      exact (congrArg (IsCoCartesianEdge q) ((cylinderEdge_eq_app (HD ≫ S) _).trans
        (congrArg (S.app _) (Subtype.ext hval : _ = (⟨_, hm⟩ : (D : SSet.{u}) _⦋1⦌))))).mpr
        (hcond b _ _ hm (isCoCartesianEdge_splitCounit _) (isCoCartesianEdge_σ hp e)))
  let L := endIncl 1 _ ≫ l
  have hL : D.ι ≫ L = S := by
    rw [← Category.assoc, endIncl_naturality, Category.assoc, hlD, reassoc_of% hHD₁]
  have hLq : L ≫ q = fst _ _ ≫ smashProj moduleEnvelope p := by
    rw [Category.assoc, hlq, reassoc_of% hH₁]
  refine ⟨L, hL, hLq, fun b e e' he he' => ?_⟩
  obtain ⟨F, hF⟩ := exists_slice L b
  refine (congrArg (IsCoCartesianEdge q) (hF e e')).mp
    (isCoCartesianEdge_of_split hp hq.1 F (fun X x => ?_) (fun {X Y} f x' hf hx' => ?_) e e' he he')
  · let ins : nerve ModuleFamily.{u} ⟶ (nerve ModuleFamily.{u} ⊗ E) ⊗ T :=
      lift (lift (𝟙 _) (SSet.const x)) (SSet.const b)
    have hins : ∀ {W : SSet.{u}} (φ : (nerve ModuleFamily.{u} ⊗ E) ⊗ T ⟶ W) z,
        (ins ≫ φ).app (op ⦋1⦌) z = φ.app (op ⦋1⦌) ((z, E.σ 0 x), T.σ 0 b) := fun φ z =>
      congrArg (φ.app _) (Prod.ext (Prod.ext rfl (const_app_one (A := nerve ModuleFamily.{u}) x z))
        (const_app_one (A := nerve ModuleFamily.{u}) b z))
    have hG : ∀ i : Fin 2, endIncl i _ ≫ (Δ[1] : SSet.{u}) ◁ ins ≫ l = ins ≫ endIncl i _ ≫ l :=
      fun i => (endIncl_naturality_assoc _ _ _).symm
    refine (congrArg (IsCoCartesianEdge q) ?_).mp
      (isCoCartesianEdge_transport_regroup hq.1 ((Δ[1] : SSet.{u}) ◁ ins ≫ l) (fun Z => ?_)
        (fun Y => ?_) X)
    · rw [hG]
      exact (hins _ _).trans (hF _ _).symm
    · rw [cylinderEdge, lift_whiskerLeft_assoc, const_comp]
      exact hle _
    · rw [hG, show endIncl 0 _ ≫ l = r ≫ S from hl₀]
      refine (congrArg (IsCoCartesianEdge q) ((hins (r ≫ S) _).trans
        (NatTrans.comp_app_apply r S _ _))).mpr ?_
      have hval : (r.app (op ⦋1⦌) ((ComposableArrows.mk₁ (splitCounit.app Y), E.σ 0 x), T.σ 0 b)).1 =
          ((ComposableArrows.mk₁ (split.map (splitCounit.app Y)).hom, E.σ 0 x), T.σ 0 b) := by
        refine Eq.trans (ConcreteCategory.congr_hom (NatTrans.congr_app hr _) _) ?_
        rw [endIncl_zero_regroupTracks]
        exact Prod.ext (Prod.ext
          (CategoryTheory.nerveMap_app_mk₁ (split ⋙ splitInclusion) (splitCounit.app Y)) rfl) rfl
      have hm := (r.app (op ⦋1⦌) ((ComposableArrows.mk₁ (splitCounit.app Y), E.σ 0 x), T.σ 0 b)).2
      rw [hval] at hm
      exact (congrArg (IsCoCartesianEdge q) (congrArg (S.app _)
        (Subtype.ext hval : _ = (⟨_, hm⟩ : (D : SSet.{u}) _⦋1⦌)))).mpr
        (hcond b _ _ hm (isCoCartesianEdge_split_map _ (isCoCartesianEdge_splitCounit Y))
          (isCoCartesianEdge_σ hp x))
  · have hm : ((ComposableArrows.mk₁ f.hom, x'), T.σ 0 b) ∈ D.obj (op ⦋1⦌) :=
      (Subcomplex.mem_unionProd_iff _ _ _).2
        (Or.inr (Or.inl ⟨ComposableArrows.mk₁ f, CategoryTheory.nerveMap_app_mk₁ splitInclusion f⟩))
    refine (congrArg (IsCoCartesianEdge q) ((hF _ _).trans ?_)).mpr (hcond b _ _ hm hf hx')
    exact congrArg (fun φ : (D : SSet.{u}) ⟶ V => φ.app (op ⦋1⦌) ⟨_, hm⟩) hL

end FieldTheoryResults.DefectTriple

end
