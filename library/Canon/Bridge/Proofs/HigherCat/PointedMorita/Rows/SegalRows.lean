/-
The Segal condition in the directions of the rows.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.SegalLast
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.ValueSquares

/-!
# The Segal condition in the directions of the rows

Let the images of the row at `(0, …, 0)` be Segal in every entry of the multi-index, over every
pointed finite set, and let the degeneracy from this row be a homotopy monomorphism on them.
Then the values of algebras form homotopy pullback squares of chains, and so do the algebras: an
object whose two restrictions are algebras is equivalent to an algebra.  So a `Γ`-object of
composite algebras in the rows is a Segal space in the directions of the rows.

## Main definitions and results

* `HigherCat.Bridge.rowAlgs`: the algebras of the rows.
* `HigherCat.Bridge.isHomotopyPullback_coreMap_rowAlgShift`
* `HigherCat.Bridge.nonempty_slice_natAdd_iso`: the slices in the directions of the rows.
* `HigherCat.Bridge.isSegalSpace_slice_natAdd`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite Limits InfinityCat
open CartesianMonoidalCategory (fst snd lift)
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace HigherCat.Bridge

/-- The cores of the maps out of `K`. -/
noncomputable def coreMaps (K : SSet.{u}) : SSet.{u} ⥤ SSet.{u} where
  obj Q := (InfinityCat.core ((ihom K).obj Q) : SSet.{u})
  map f := InfinityCat.coreMap ((ihom K).map f)
  map_id Q := by rw [CategoryTheory.Functor.map_id, InfinityCat.coreMap_id]
  map_comp f g := by rw [CategoryTheory.Functor.map_comp, InfinityCat.coreMap_comp]

variable {m n : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}} (k : SegalGamma) (I : Fin n → SimplexCategory)

/-- The maps of values compose. -/
theorem valueMap_comp {l l' l'' : Fin m → SimplexCategory} (w : l ⟶ l') (w' : l' ⟶ l'') :
    rowValueMap π k I w' ≫ rowValueMap π k I w = rowValueMap π k I (w ≫ w') := by
  refine (cancel_mono (valueIncl π k I l)).1 ?_
  rw [Category.assoc, valueMap_incl, valueMap_incl]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (valueMap_incl k I w')).trans ?_)
  rw [Category.assoc, ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
    ← op_comp]

variable (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal (π.app l))
  (hdeg : ∀ (l : Fin m → SimplexCategory) (e : (𝒱.obj (op (zeroIndex m))) _⦋1⦌),
    IsCoCartesianEdge (π.app (op (zeroIndex m))) e →
      IsCoCartesianEdge (π.app (op l)) ((𝒱.map (toZero l).op).app _ e))

include hπ hdeg

/-- The maps of algebras compose. -/
theorem rowAlgShift_comp {l l' l'' : Fin m → SimplexCategory} (w : l ⟶ l') (w' : l' ⟶ l'') :
    rowAlgShift k I hπ hdeg w' ≫ rowAlgShift k I hπ hdeg w =
      rowAlgShift k I hπ hdeg (w ≫ w') := by
  have : Mono (rowAlgIncl π k I l) := mono_comp _ _
  refine (cancel_mono (rowAlgIncl π k I l)).1 ?_
  rw [Category.assoc, rowAlgShift_incl, rowAlgShift_incl]
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (rowAlgShift_incl k I hπ hdeg w')).trans ?_)
  rw [Category.assoc, ← CategoryTheory.Functor.map_comp, ← MonoidalCategory.comp_whiskerRight,
    ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, ← op_comp]

/-- With no change of row the algebras stay. -/
theorem rowAlgShift_id (l : Fin m → SimplexCategory) :
    rowAlgShift k I hπ hdeg (𝟙 l) = 𝟙 _ := by
  have : Mono (rowAlgIncl π k I l) := mono_comp _ _
  refine (cancel_mono (rowAlgIncl π k I l)).1 ?_
  rw [rowAlgShift_incl, op_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    MonoidalCategory.id_whiskerRight, CategoryTheory.Functor.map_id, Category.comp_id,
    Category.id_comp]

/-- The algebras of the rows. -/
noncomputable def rowAlgs : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u} where
  obj l := (rowAlg π n k I l.unop : SSet.{u})
  map f := rowAlgShift k I hπ hdeg f.unop
  map_id l := rowAlgShift_id k I hπ hdeg l.unop
  map_comp f g := (rowAlgShift_comp k I hπ hdeg g.unop f.unop).symm

/-- Every algebra of a row is the image of one of the row at `(0, …, 0)`. -/
theorem exists_eq_rowAlgShift_toZero {l : Fin m → SimplexCategory}
    (a : (rowAlg π n k I l : SSet.{u}) _⦋0⦌) :
    ∃ a₀ : (rowAlg π n k I (zeroIndex m) : SSet.{u}) _⦋0⦌,
      (rowAlgShift k I hπ hdeg (toZero l)).app _ a₀ = a := by
  obtain ⟨c, hc⟩ := exists_compositeAlg_of_rowAlg a
  let a₀ : (rowAlg π n k I (zeroIndex m) : SSet.{u}) _⦋0⦌ :=
    ⟨c.1, compositeAlg_le_rowAlg_zero _ c.2⟩
  refine ⟨a₀, Subtype.ext (rowIncl_injective π k I l _ (Eq.trans ?_ hc.symm))⟩
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app
    (rowAlgShift_incl k I hπ hdeg (toZero l)) (op ⦋0⦌)) a₀
  simp only [rowAlgIncl, NatTrans.comp_app_apply, Subfunctor.ι_app,
    ConcreteCategory.hom_ofHom] at e
  exact e

section Slices

variable (hn : 1 ≤ n)
  (hgood : ∀ (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
    IsDeltaOfSymmetric (π.app (op (zeroIndex m))) r → HasGoodRelativeTensorProducts r)

include hn hgood

omit k I in
/-- In the directions of the rows a `Γ`-object of composite algebras consists of the chains of
algebras of the rows. -/
theorem nonempty_slice_natAdd_iso {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)}
    (hY : IsAlgRows π n Y) (k : SegalGamma) (i : Fin m) (K : Fin (n + 1 + m) → SimplexCategory) :
    Nonempty ((Y.obj k).slice (Fin.natAdd (n + 1) i) K ≅
      (sliceFunctor i ((dropFunctor (n + 1) m).obj K)).op ⋙
        rowAlgs k ((initFunctor n).obj ((takeFunctor (n + 1) m).obj K)) hπ hdeg ⋙
          coreMaps (SSet.stdSimplex.{u}.obj ((takeFunctor (n + 1) m).obj K (Fin.last n)))) := by
  let i' := Fin.natAdd (n + 1) i
  let I := (initFunctor n).obj ((takeFunctor (n + 1) m).obj K)
  let l := (dropFunctor (n + 1) m).obj K
  let J := (takeFunctor (n + 1) m).obj K (Fin.last n)
  have hI : (Functor.const SimplexCategory).obj I =
      sliceFunctor i' K ⋙ takeFunctor (n + 1) m ⋙ initFunctor n := Functor.pi_ext _ _ fun t =>
    (sliceFunctor_comp_eval_of_ne (i := i') (j := Fin.castAdd m t.castSucc)
      (fun h => by simp [i', Fin.ext_iff] at h; omega) K).symm
  have hl : sliceFunctor i l = sliceFunctor i' K ⋙ dropFunctor (n + 1) m :=
    Functor.pi_ext _ _ fun t => by
      by_cases h : t = i
      · subst h
        exact (sliceFunctor_comp_eval_self t l).trans (sliceFunctor_comp_eval_self _ K).symm
      · exact (sliceFunctor_comp_eval_of_ne h l).trans (sliceFunctor_comp_eval_of_ne
          (j := Fin.natAdd (n + 1) t) (fun e => h (Fin.natAdd_injective _ _ e)) K).symm
  have hj : (Functor.const SimplexCategory).obj J = sliceFunctor i' K ⋙ takeFunctor (n + 1) m ⋙
      Pi.eval (fun _ => SimplexCategory) (Fin.last n) :=
    (sliceFunctor_comp_eval_of_ne (i := i') (j := Fin.castAdd m (Fin.last n))
      (fun h => by simp [i', Fin.ext_iff] at h; omega) K).symm
  let Δj := SSet.stdSimplex.{u}.obj J
  refine nonempty_restriction_iso hπ hdeg hn hgood hY k (sliceFunctor i' K) (eqToIso hI)
    (eqToIso hl) (eqToIso hj) _ (fun a => chainsIncl k π I ((sliceFunctor i l).obj a) J)
    (fun a => mono_chainsIncl k π I ((sliceFunctor i l).obj a) J) (fun _ => rfl) fun {a b} f => ?_
  show InfinityCat.coreMap _ ≫ chainsIncl k π I _ J = chainsIncl k π I _ J ≫
    tripleMap 𝒱 k (𝟙 I) ((sliceFunctor i l).map f) (𝟙 J)
  have eS : shapeMap 𝒱 k (𝟙 I) ((sliceFunctor i l).map f) = (ihom (NDelta.over.{u} I)).map
      ((ihom (gammaUnder.{u}.obj (op k))).map (𝒱.map ((sliceFunctor i l).map f).op) ▷
        NDelta.{u} n) := by
    refine (congrArg (_ ≫ ·) ((congrArg
      (fun F : NDelta.over.{u} I ⟶ NDelta.over.{u} I => (MonoidalClosed.pre F).app _)
      (show _ = 𝟙 _ from (NDelta.overFunctor.{u} n).map_id I)).trans ?_)).trans
        (Category.comp_id _)
    rw [MonoidalClosed.pre_id]
    rfl
  have eT : tripleMap 𝒱 k (𝟙 I) ((sliceFunctor i l).map f) (𝟙 J) =
      (ihom Δj).map (shapeMap 𝒱 k (𝟙 I) ((sliceFunctor i l).map f)) := by
    refine (congrArg (_ ≫ ·) ((congrArg
      (fun F : Δj ⟶ Δj => (MonoidalClosed.pre F).app _)
      (show _ = 𝟙 _ from SSet.stdSimplex.{u}.map_id J)).trans ?_)).trans (Category.comp_id _)
    rw [MonoidalClosed.pre_id]
    rfl
  rw [eT, eS]
  simp only [chainsIncl, Category.assoc]
  refine (InfinityCat.coreMap_ι_assoc _ _).trans (congrArg (Subcomplex.ι _ ≫ ·) ?_)
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
    ← CategoryTheory.Functor.map_comp]
  exact ((ihom Δj).map_comp _ _).symm.trans (congrArg (ihom Δj).map
    ((rowAlgShift_incl k I hπ hdeg _).trans (Category.assoc _ _ _)))

end Slices

variable
  (hmono : ∀ (l : Fin m → SimplexCategory) (c : NFin.{u} _⦋0⦌) (j : ℕ),
    IsHomotopyPullback (InfinityCat.coreMap ((ihom (Δ[j] : SSet.{u})).map (𝟙 _)))
      (InfinityCat.coreMap ((ihom (Δ[j] : SSet.{u})).map (𝟙 _)))
      (InfinityCat.coreMap ((ihom (Δ[j] : SSet.{u})).map
        (fibreOverMap ((imageRow 𝒱).map (toZero l).op) (imageRow_map_proj π (toZero l)) c)))
      (InfinityCat.coreMap ((ihom (Δ[j] : SSet.{u})).map
        (fibreOverMap ((imageRow 𝒱).map (toZero l).op) (imageRow_map_proj π (toZero l)) c))))

section Square

variable {lW lX lY lZ : Fin m → SimplexCategory} {w₁ : lX ⟶ lW} {w₂ : lY ⟶ lW} {v₁ : lZ ⟶ lX}
  {v₂ : lZ ⟶ lY}

/-- A square of rows which is fibrewise a homotopy pullback square of the images gives one of the
chains of values. -/
theorem isHomotopyPullback_coreMap_valueMap (hw : v₁ ≫ w₁ = v₂ ≫ w₂)
    (hsq : ∀ (c : NFin.{u} _⦋0⦌) (j : ℕ), IsHomotopyPullback
      (InfinityCat.coreMap ((ihom (Δ[j] : SSet.{u})).map
        (fibreOverMap ((imageRow 𝒱).map w₁.op) (imageRow_map_proj π w₁) c)))
      (InfinityCat.coreMap ((ihom (Δ[j] : SSet.{u})).map
        (fibreOverMap ((imageRow 𝒱).map w₂.op) (imageRow_map_proj π w₂) c)))
      (InfinityCat.coreMap ((ihom (Δ[j] : SSet.{u})).map
        (fibreOverMap ((imageRow 𝒱).map v₁.op) (imageRow_map_proj π v₁) c)))
      (InfinityCat.coreMap ((ihom (Δ[j] : SSet.{u})).map
        (fibreOverMap ((imageRow 𝒱).map v₂.op) (imageRow_map_proj π v₂) c))))
    (J : SSet.{u}) :
    IsHomotopyPullback (SSet.coreMap ((ihom J).map (rowValueMap π k I w₁)))
      (SSet.coreMap ((ihom J).map (rowValueMap π k I w₂)))
      (SSet.coreMap ((ihom J).map (rowValueMap π k I v₁)))
      (SSet.coreMap ((ihom J).map (rowValueMap π k I v₂))) := by
  have hc : ∀ l, IsCoCartesianFibration
      ((imageRowProj π).app (op l) : (imageRow 𝒱).obj (op l) ⟶ NFin.{u}) := fun l =>
    isCoCartesianFibration_imageRowProj (fun l => (hπ l).1) hdeg (op l)
  have he : ∀ {l l' : Fin m → SimplexCategory} (w : l ⟶ l') (e : ((imageRow 𝒱).obj (op l')) _⦋1⦌),
      IsCoCartesianEdge ((imageRowProj π).app (op l')) e →
        IsCoCartesianEdge ((imageRowProj π).app (op l)) (((imageRow 𝒱).map w.op).app _ e) :=
    fun w _ h => isCoCartesianEdge_imageRow_map (fun l => (hπ l).1) hdeg w.op h
  have hw' : (imageRow 𝒱).map w₁.op ≫ (imageRow 𝒱).map v₁.op =
      (imageRow 𝒱).map w₂.op ≫ (imageRow 𝒱).map v₂.op := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, ← op_comp,
      ← op_comp, hw]
  have := fun l => quasicategory_valueHom hπ (k := k) (I := I) (l := l)
  have h := SSet.isHomotopyPullback_coreMap_ihom FinPtd.ofSegal.{u} FinPtd.toSegal.{u} rfl rfl
    (hc lW) (hc lX) (hc lY) (hc lZ) (imageRow_map_proj π w₁) (imageRow_map_proj π w₂)
    (imageRow_map_proj π v₁) (imageRow_map_proj π v₂) hw' (he w₁) (he w₂) (he v₁) (he v₂) hsq
    (NDelta.over.{u} I ⊗ J)
  refine (isHomotopyPullback_coreMap_iff_sset ?_).1
    (SSet.isHomotopyPullback_coreMap_ihom_fibreOverMap (hc lW) (hc lX) (hc lY) (hc lZ)
      (imageRow_map_proj π w₁) (imageRow_map_proj π w₂) (imageRow_map_proj π v₁)
      (imageRow_map_proj π v₂) h (valueBase k I))
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, valueMap_comp,
    valueMap_comp, hw]

include hmono in
/-- The degeneracy from the row at `(0, …, 0)` is a homotopy monomorphism on values. -/
theorem isHomotopyPullback_diag_coreMap_valueMap (l : Fin m → SimplexCategory) (J : SSet.{u}) :
    IsHomotopyPullback (𝟙 _) (𝟙 _) (SSet.coreMap ((ihom J).map (rowValueMap π k I (toZero l))))
      (SSet.coreMap ((ihom J).map (rowValueMap π k I (toZero l)))) := by
  have hid : ∀ c, fibreOverMap ((imageRow 𝒱).map (𝟙 (zeroIndex m)).op)
      (imageRow_map_proj π (𝟙 _)) c = 𝟙 _ := fun c =>
    (cancel_mono (Subcomplex.ι _)).1 (by
      rw [fibreOverMap_ι, op_id, CategoryTheory.Functor.map_id, Category.comp_id,
        Category.id_comp])
  have h := isHomotopyPullback_coreMap_valueMap k I hπ hdeg (w₁ := 𝟙 _) (w₂ := 𝟙 _)
    (v₁ := toZero l) (v₂ := toZero l) rfl (fun c j => by
      rw [hid]
      exact hmono l c j) J
  have hid' : rowValueMap π k I (𝟙 (zeroIndex m)) = 𝟙 _ := (cancel_mono (valueIncl π k I _)).1 (by
    rw [valueMap_incl, op_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      Category.comp_id, Category.id_comp])
  have := fun l => quasicategory_valueHom hπ (k := k) (I := I) (l := l)
  rwa [hid', CategoryTheory.Functor.map_id, SSet.coreMap_id] at h

include hmono in
/-- A square of rows which is fibrewise a homotopy pullback square of the images gives one of the
chains of algebras. -/
theorem isHomotopyPullback_coreMap_rowAlgShift (hw : v₁ ≫ w₁ = v₂ ≫ w₂)
    (hsq : ∀ (c : NFin.{u} _⦋0⦌) (j : ℕ), IsHomotopyPullback
      (InfinityCat.coreMap ((ihom (Δ[j] : SSet.{u})).map
        (fibreOverMap ((imageRow 𝒱).map w₁.op) (imageRow_map_proj π w₁) c)))
      (InfinityCat.coreMap ((ihom (Δ[j] : SSet.{u})).map
        (fibreOverMap ((imageRow 𝒱).map w₂.op) (imageRow_map_proj π w₂) c)))
      (InfinityCat.coreMap ((ihom (Δ[j] : SSet.{u})).map
        (fibreOverMap ((imageRow 𝒱).map v₁.op) (imageRow_map_proj π v₁) c)))
      (InfinityCat.coreMap ((ihom (Δ[j] : SSet.{u})).map
        (fibreOverMap ((imageRow 𝒱).map v₂.op) (imageRow_map_proj π v₂) c))))
    (J : SSet.{u}) :
    IsHomotopyPullback (SSet.coreMap ((ihom J).map (rowAlgShift k I hπ hdeg w₁)))
      (SSet.coreMap ((ihom J).map (rowAlgShift k I hπ hdeg w₂)))
      (SSet.coreMap ((ihom J).map (rowAlgShift k I hπ hdeg v₁)))
      (SSet.coreMap ((ihom J).map (rowAlgShift k I hπ hdeg v₂))) := by
  have := fun l => quasicategory_valueHom hπ (k := k) (I := I) (l := l)
  have := fun l => quasicategory_rowAlg (n := n) hπ k I l
  have := fun (Q : SSet.{u}) [Quasicategory Q] =>
    SSet.kanComplex_core_of_quasicategory ((ihom J).obj Q)
  have := fun (Q : SSet.{u}) [Quasicategory Q] => SSet.kanComplex_core_of_quasicategory Q
  have hV := isHomotopyPullback_coreMap_valueMap k I hπ hdeg hw hsq J
  have h₀ := isHomotopyPullback_coreMap_of_point
    (by rw [valueMap_comp, valueMap_comp, hw]) 
    (isHomotopyPullback_coreMap_valueMap k I hπ hdeg hw hsq (Δ[0] : SSet.{u}))
  let η := fun l => SSet.coreMap ((ihom J).map (rowAlgValue π k I l))
  refine isHomotopyPullback_of_parts hV (ηW := η lW) (ηX := η lX) (ηY := η lY) (ηZ := η lZ)
    ?_ ?_ ?_ ?_ ?_ (isHomotopyPullback_diag_coreMap_rowAlgValue hπ J)
    (isHomotopyPullback_diag_coreMap_rowAlgValue hπ J)
    (isHomotopyPullback_diag_coreMap_rowAlgValue hπ J)
    (isHomotopyPullback_diag_coreMap_rowAlgValue hπ J) fun z x y hx hy => ?_
  iterate 4
    rw [← SSet.coreMap_comp, ← SSet.coreMap_comp, ← CategoryTheory.Functor.map_comp,
      ← CategoryTheory.Functor.map_comp, rowAlgShift_value]
  · rw [← SSet.coreMap_comp, ← SSet.coreMap_comp, ← CategoryTheory.Functor.map_comp,
      ← CategoryTheory.Functor.map_comp, rowAlgShift_comp, rowAlgShift_comp, hw]
  refine exists_rowAlg_chain hπ z fun v => ?_
  let G := SSet.coreMap (rowAlgShift k I hπ hdeg (toZero lW) ≫ rowAlgValue π k I lW)
  have hG : ∀ {l : Fin m → SimplexCategory} (w : l ⟶ lW),
      G ≫ SSet.coreMap (rowValueMap π k I w) =
        SSet.coreMap (rowAlgShift k I hπ hdeg (toZero l) ≫ rowAlgValue π k I l) := fun {l} w => by
    have e : w ≫ toZero lW = toZero l :=
      funext fun _ => SimplexCategory.isTerminalZero.hom_ext _ _
    rw [← SSet.coreMap_comp]
    refine congrArg SSet.coreMap ?_
    rw [Category.assoc, ← rowAlgShift_value k I hπ hdeg w, ← Category.assoc, rowAlgShift_comp, e]
  have hm : IsHomotopyPullback (𝟙 _) (𝟙 _)
      (G ≫ SSet.coreMap (rowValueMap π k I w₁) ≫ SSet.coreMap (rowValueMap π k I v₁))
      (G ≫ SSet.coreMap (rowValueMap π k I w₁) ≫ SSet.coreMap (rowValueMap π k I v₁)) := by
    rw [← Category.assoc, hG, ← SSet.coreMap_comp, Category.assoc,
      ← rowAlgShift_value k I hπ hdeg v₁, ← Category.assoc, rowAlgShift_comp,
      show v₁ ≫ toZero lX = toZero lZ from
        funext fun _ => SimplexCategory.isTerminalZero.hom_ext _ _,
      rowAlgShift_value, SSet.coreMap_comp]
    exact isHomotopyPullback_diag_comp
      (isHomotopyPullback_diag_coreMap_of_point
        (isHomotopyPullback_diag_coreMap_rowAlgValue hπ (Δ[0] : SSet.{u})))
      (isHomotopyPullback_diag_coreMap_of_point
        (isHomotopyPullback_diag_coreMap_valueMap k I hπ hdeg hmono lZ (Δ[0] : SSet.{u})))
  obtain ⟨x₀, hx₀⟩ := exists_eq_rowAlgShift_toZero k I hπ hdeg ((evalAt v _).app _ x.1)
  obtain ⟨y₀, hy₀⟩ := exists_eq_rowAlgShift_toZero k I hπ hdeg ((evalAt v _).app _ y.1)
  have hx' : SSet.π₀.mk ((G ≫ SSet.coreMap (rowValueMap π k I w₁)).app _
        ⟨x₀, Canon.vertex_mem_core x₀⟩) =
      SSet.π₀.mk ((SSet.coreMap (rowValueMap π k I w₁)).app _
        ⟨(evalAt v _).app _ z.1, Canon.vertex_mem_core _⟩) := by
    rw [hG]
    show coreClass ((rowAlgValue π k I lX).app _ ((rowAlgShift k I hπ hdeg (toZero lX)).app _ x₀)) =
      coreClass ((rowValueMap π k I w₁).app _ _)
    rw [hx₀]
    exact (congrArg coreClass (evalAt_app_map v _ x.1)).symm.trans
      ((coreClass_eq_of_π₀_mk_eq v hx).trans (congrArg coreClass (evalAt_app_map v _ z.1)))
  have hy' : SSet.π₀.mk ((G ≫ SSet.coreMap (rowValueMap π k I w₂)).app _
        ⟨y₀, Canon.vertex_mem_core y₀⟩) =
      SSet.π₀.mk ((SSet.coreMap (rowValueMap π k I w₂)).app _
        ⟨(evalAt v _).app _ z.1, Canon.vertex_mem_core _⟩) := by
    rw [hG]
    show coreClass ((rowAlgValue π k I lY).app _ ((rowAlgShift k I hπ hdeg (toZero lY)).app _ y₀)) =
      coreClass ((rowValueMap π k I w₂).app _ _)
    rw [hy₀]
    exact (congrArg coreClass (evalAt_app_map v _ y.1)).symm.trans
      ((coreClass_eq_of_π₀_mk_eq v hy).trans (congrArg coreClass (evalAt_app_map v _ z.1)))
  obtain ⟨c, hc⟩ := exists_image_of_isHomotopyPullback h₀ G hm _ _ _ hx' hy'
  exact ⟨(rowAlgShift k I hπ hdeg (toZero lW)).app _ c.1, hc⟩

end Square

variable
  (hseg : ∀ (i : Fin m) (l : Fin m → SimplexCategory) (p q : ℕ) (c : NFin.{u} _⦋0⦌) (j : ℕ),
    let φ₁ := (sliceFunctor i l).map (SimplexCategory.subinterval (n := p + q) 0 p (by omega))
    let φ₂ := (sliceFunctor i l).map (SimplexCategory.subinterval (n := p + q) p q le_rfl)
    let ψ₁ := (sliceFunctor i l).map (SimplexCategory.const ⦋0⦌ ⦋p⦌ (Fin.last p))
    let ψ₂ := (sliceFunctor i l).map (SimplexCategory.const ⦋0⦌ ⦋q⦌ 0)
    IsHomotopyPullback
      (InfinityCat.coreMap ((ihom (Δ[j] : SSet.{u})).map
        (fibreOverMap ((imageRow 𝒱).map φ₁.op) (imageRow_map_proj π φ₁) c)))
      (InfinityCat.coreMap ((ihom (Δ[j] : SSet.{u})).map
        (fibreOverMap ((imageRow 𝒱).map φ₂.op) (imageRow_map_proj π φ₂) c)))
      (InfinityCat.coreMap ((ihom (Δ[j] : SSet.{u})).map
        (fibreOverMap ((imageRow 𝒱).map ψ₁.op) (imageRow_map_proj π ψ₁) c)))
      (InfinityCat.coreMap ((ihom (Δ[j] : SSet.{u})).map
        (fibreOverMap ((imageRow 𝒱).map ψ₂.op) (imageRow_map_proj π ψ₂) c))))
  (hn : 1 ≤ n)
  (hgood : ∀ (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
    IsDeltaOfSymmetric (π.app (op (zeroIndex m))) r → HasGoodRelativeTensorProducts r)

include hmono hseg hn hgood

omit k I in
/-- A `Γ`-object of composite algebras in rows is a Segal space in the directions of the rows
when the images of the row at `(0, …, 0)` are, over every pointed finite set, and its degeneracy
is a homotopy monomorphism there. -/
theorem isSegalSpace_slice_natAdd {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)}
    (hY : IsAlgRows π n Y) (k : SegalGamma) (i : Fin m)
    (K : Fin (n + 1 + m) → SimplexCategory) :
    IsSegalSpace ((Y.obj k).slice (Fin.natAdd (n + 1) i) K) := by
  let I := (initFunctor n).obj ((takeFunctor (n + 1) m).obj K)
  let l := (dropFunctor (n + 1) m).obj K
  let J := SSet.stdSimplex.{u}.obj ((takeFunctor (n + 1) m).obj K (Fin.last n))
  have := fun l => quasicategory_rowAlg (n := n) hπ k I l
  refine (nonempty_slice_natAdd_iso hπ hdeg hn hgood hY k i K).elim fun e => IsSegalSpace.of_iso
    e.symm ⟨fun a => InfinityCat.kanComplex_core ((ihom J).obj (rowAlg π n k I _)), fun p q => ?_⟩
  have hw : (sliceFunctor i l).map (SimplexCategory.const ⦋0⦌ ⦋p⦌ (Fin.last p)) ≫
      (sliceFunctor i l).map (SimplexCategory.subinterval (n := p + q) 0 p (by omega)) =
      (sliceFunctor i l).map (SimplexCategory.const ⦋0⦌ ⦋q⦌ 0) ≫
        (sliceFunctor i l).map (SimplexCategory.subinterval (n := p + q) p q le_rfl) := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
    refine congrArg _ (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => Fin.ext ?_)))
    simp [SimplexCategory.subinterval, SimplexCategory.const, SimplexCategory.comp_toOrderHom]
    exact (Nat.zero_add p).symm
  have h := (isHomotopyPullback_coreMap_iff_sset (by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, rowAlgShift_comp,
      rowAlgShift_comp, hw])).2 (isHomotopyPullback_coreMap_rowAlgShift k I hπ hdeg hmono hw
        (fun c j => hseg i l p q c j) J)
  exact h

end HigherCat.Bridge
