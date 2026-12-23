import Canon.Lemmas.DerivedGeometry.DG.HorizontalRegroup
import Canon.Lemmas.DerivedGeometry.DG.TensorConnection
import Mathlib.CategoryTheory.FiberedCategory.Cocartesian

/-!
# Tuples of connections as an opfibration over pointed finite sets

Along a pointed map, a tuple of semifree modules with connections maps to the tuple of the tensor
products over the fibres, and this map is strongly coCartesian.

## Main definitions and results

* `DerivedGeometry.ConnectionTuples.positions δ`: the functor to pointed finite sets.
* `DerivedGeometry.ConnectionTuples.isStronglyCocartesian_of_gens`: a map that sends the tuples of
  generators bijectively to the generators is strongly coCartesian.
* `DerivedGeometry.ConnectionTuples.tensorTuple X α`, `DerivedGeometry.ConnectionTuples.toTensor`.
* `DerivedGeometry.ConnectionTuples.isStronglyCocartesian_toTensor`.
-/

universe u

open CategoryTheory InfinityCat DerivedGeometry.Koszul

namespace DerivedGeometry.ConnectionTuples

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} {δ : DGDerivation R}

variable (δ) in
/-- The functor to pointed finite sets. -/
noncomputable abbrev positions : ConnectionTuples δ ⥤ FinPtd.{u + 1} :=
  forget δ ⋙ SemifreeOperators.toFinPtd R

/-- A map of tuples from a pointed map and horizontal multilinear maps over the fibres. -/
noncomputable def homMk {X Y : ConnectionTuples δ} (α : X.index ⟶ Y.index)
    (f : ∀ j, MultilinearMap (𝟙 R.obj) (fun a => (X.obj a).toSemifree.toDGModule) (fibre α j)
      (Y.obj j).toSemifree.toDGModule)
    (hf : ∀ j x, (Y.obj j).del ((f j).toFun x) =
      ∑ a ∈ fibre α j, (f j).toFun (DGModule.slot x a ((X.obj a).derive (x a)))) : X ⟶ Y :=
  ⟨⟨⟨𝟙 R, α, f⟩, rfl⟩, hf⟩

/-- The data of a map of tuples. -/
theorem exists_eq_homMk {X Y : ConnectionTuples δ} (h : X ⟶ Y) :
    ∃ α f hf, h = homMk (δ := δ) (X := X) (Y := Y) α f hf := by
  obtain ⟨⟨⟨φ, α, f⟩, hφ⟩, hh⟩ := h
  obtain rfl : φ = 𝟙 R := hφ
  exact ⟨α, f, hh, rfl⟩

/-- The multilinear maps of a composite. -/
theorem comp_maps {X Y Z : ConnectionTuples δ} (F : X ⟶ Y) (G : Y ⟶ Z) (l : Fin Z.index.card)
    (x : ∀ a, ((X.obj a).toSemifree.toDGModule).Homog) :
    ((F ≫ G).1.1.maps l).toFun x = regroupValue F.1.1.maps (G.1.1.maps l).toFun
      (fibre (F.1.1.indexHom ≫ G.1.1.indexHom : X.index ⟶ Z.index) l) x :=
  rfl

section Generators

variable {X Y : ConnectionTuples δ} {α : X.index ⟶ Y.index}
  {f₀ : ∀ j, MultilinearMap (𝟙 R.obj) (fun a => (X.obj a).toSemifree.toDGModule) (fibre α j)
    (Y.obj j).toSemifree.toDGModule}
  {e : ∀ j, (Y.obj j).toSemifree.basis ≃ Gens (fun a => (X.obj a).toSemifree) (fibre α j)}
  (he : ∀ j b, (f₀ j).value (genTuple (M := fun a => (X.obj a).toSemifree) (e j b)) =
    (Y.obj j).toSemifree.gen b)

include he

/-- If the generators are the values on the tuples of generators, then every tuple of generators
is a tuple of values. -/
theorem exists_values_eq_genTuple {T : Finset (Fin Y.index.card)}
    (b : Gens (fun j => (Y.obj j).toSemifree) T) :
    ∃ x, ∀ j ∈ T, MultilinearMap.values f₀ x j = genTuple b j := by
  classical
  let x : ∀ a, ((X.obj a).toSemifree.toDGModule).Homog := fun a =>
    if h : ∃ j ∈ T, α a = some j then
      genTuple (M := fun a => (X.obj a).toSemifree) (S := fibre α h.choose)
        (e _ (b ⟨h.choose, h.choose_spec.1⟩)) a
    else DGModule.zeroHomog _
  refine ⟨x, fun j hj => ?_⟩
  rw [genTuple_of_mem b hj, ← he]
  have hx : ∀ a ∈ fibre α j, x a =
      genTuple (M := fun a => (X.obj a).toSemifree) (S := fibre α j) (e j (b ⟨j, hj⟩)) a := by
    intro a ha
    have h : ∃ i ∈ T, α a = some i := ⟨j, hj, mem_fibre.1 ha⟩
    have key : ∀ (i : Fin Y.index.card) (hi : i ∈ T), i = j →
        genTuple (M := fun a => (X.obj a).toSemifree) (S := fibre α i) (e i (b ⟨i, hi⟩)) a =
          genTuple (M := fun a => (X.obj a).toSemifree) (S := fibre α j) (e j (b ⟨j, hj⟩)) a := by
      rintro i hi rfl
      rfl
    simp only [x, dif_pos h]
    exact key _ _ (Option.some_injective _ (h.choose_spec.2.symm.trans (mem_fibre.1 ha)))
  exact DGModule.Homog.ext
    (Finset.sum_congr rfl fun a ha => congrArg DGModule.Homog.degree (hx a ha)) ((f₀ j).congr' hx)

variable (hf₀ : ∀ j x, (Y.obj j).del ((f₀ j).toFun x) =
  ∑ a ∈ fibre α j, (f₀ j).toFun (DGModule.slot x a ((X.obj a).derive (x a))))

/-- Maps out of a tuple factor uniquely through a map that sends the tuples of generators
bijectively to the generators, over a factor of their maps of positions. -/
theorem existsUnique_comp_of_gens {Z : ConnectionTuples δ} (β : Y.index ⟶ Z.index)
    (h : X ⟶ Z) (hh : h.1.1.indexHom = α ≫ β) :
    ∃! χ : Y ⟶ Z, χ.1.1.indexHom = β ∧ homMk α f₀ hf₀ ≫ χ = h := by
  obtain ⟨γ, hf, hhor, rfl⟩ := exists_eq_homMk h
  obtain rfl : γ = α ≫ β := hh
  have key : ∀ l, ∃! G : MultilinearMap (𝟙 R.obj) (fun j => (Y.obj j).toSemifree.toDGModule)
      (fibre β l) (Z.obj l).toSemifree.toDGModule, ∀ x,
        regroupValue f₀ G.toFun (fibre (α ≫ β : X.index ⟶ Z.index) l) x = (hf l).toFun x := by
    intro l
    obtain ⟨G, hG, huniq⟩ := existsUnique_comp_eq (ψ := 𝟙 R.obj)
      (M₀ := fun a => (X.obj a).toSemifree) (Y := fun j => (Y.obj j).toSemifree) f₀ e he
      (isPreimage_fibre α β l) (hf l)
    exact ⟨G, fun x => congrArg (fun H => H.toFun x) hG,
      fun G' hG' => huniq G' (MultilinearMap.ext hG')⟩
  choose G hG huniq using key
  have hhorG : ∀ l y, (Z.obj l).del ((G l).toFun y) =
      ∑ j ∈ fibre β l, (G l).toFun (DGModule.slot y j ((Y.obj j).derive (y j))) := fun l y => by
    refine sub_eq_zero.1 (horizontalDefect_eq_zero_of_regroup (Y := Y.obj) (D := (Z.obj l).del) f₀
      (isPreimage_fibre α β l) (G l).isGradedMultilinear (Z.obj l).del_mem (Z.obj l).del_smul hf₀
      (fun b => exists_values_eq_genTuple he b) (fun x => ?_) y)
    rw [horizontalDefect, funext (hG l), sub_eq_zero]
    exact hhor l x
  refine ⟨homMk β G hhorG, ⟨rfl, ?_⟩, ?_⟩
  · exact Subtype.ext (Subtype.ext
      (ModuleTuple.Hom.ext (Category.id_comp _) rfl fun l x => hG l x))
  · rintro χ ⟨hχ, hcomp⟩
    obtain ⟨β', G', hG', rfl⟩ := exists_eq_homMk χ
    obtain rfl : β' = β := hχ
    obtain rfl : G' = G := funext fun l => huniq l (G' l) fun x =>
      congrArg (fun K : X ⟶ Z => (K.1.1.maps l).toFun x) hcomp
    rfl

/-- A map that sends the tuples of generators bijectively to the generators is strongly
coCartesian. -/
theorem isStronglyCocartesian_of_gens :
    (positions δ).IsStronglyCocartesian
      (show (positions δ).obj X ⟶ (positions δ).obj Y from α) (homMk α f₀ hf₀) := by
  refine { toIsHomLift := IsHomLift.map (positions δ) (homMk α f₀ hf₀),
           universal_property' := fun {Z} g φ' hφ' => ?_ }
  have h : φ'.1.1.indexHom = α ≫ g := (IsHomLift.eq_of_isHomLift (positions δ)
    ((show (positions δ).obj X ⟶ (positions δ).obj Y from α) ≫ g) φ').symm
  obtain ⟨χ, ⟨hχ, hcomp⟩, huniq⟩ := existsUnique_comp_of_gens he hf₀ g φ' h
  refine ⟨χ, ⟨?_, hcomp⟩, fun χ' h' => huniq χ' ⟨?_, h'.2⟩⟩
  · rw [show g = (positions δ).map χ from hχ.symm]
    exact IsHomLift.map (positions δ) χ
  · have := h'.1
    exact (IsHomLift.eq_of_isHomLift (positions δ) g χ').symm

end Generators

variable (X : ConnectionTuples δ) {m : ℕ} (α : X.index ⟶ FinPtd.of.{u} m)

/-- The tuple of tensor products over the fibres of a pointed map. -/
noncomputable abbrev tensorTuple : ConnectionTuples δ :=
  ⟨FinPtd.of m, fun j => tensorConnection X.obj (fibre α j)⟩

/-- The map to the tuple of tensor products. -/
noncomputable def toTensor : X ⟶ tensorTuple X α :=
  homMk (Y := tensorTuple X α) α (fun j => connectionTensorMap X.obj (fibre α j))
    fun j x => tensorDel_universal X.obj (fibre α j) x

/-- The universal map of a tensor product sends a tuple of generators to a generator. -/
theorem value_connectionTensorMap (j : Fin m)
    (b : Gens (fun a => (X.obj a).toSemifree) (fibre α j)) :
    (connectionTensorMap X.obj (fibre α j)).value
        (genTuple (M := fun a => (X.obj a).toSemifree) b) =
      ((tensorTuple X α).obj j).toSemifree.gen b :=
  DGModule.Homog.ext (sum_degree_genTuple (M := fun a => (X.obj a).toSemifree) (S := fibre α j) b)
    (semifreeTensorMap_genTuple _ _ _ b)

/-- Maps out of a tuple factor uniquely through the tensor products over a factor of their maps
of positions. -/
theorem existsUnique_toTensor_comp {Z : ConnectionTuples δ} (β : FinPtd.of.{u} m ⟶ Z.index)
    (h : X ⟶ Z) (hh : h.1.1.indexHom = α ≫ β) :
    ∃! χ : tensorTuple X α ⟶ Z, χ.1.1.indexHom = β ∧ toTensor X α ≫ χ = h :=
  existsUnique_comp_of_gens (Y := tensorTuple X α) (e := fun _ => Equiv.refl _)
    (value_connectionTensorMap X α) (fun j x => tensorDel_universal X.obj (fibre α j) x) β h hh

/-- The map to the tuple of tensor products is strongly coCartesian. -/
theorem isStronglyCocartesian_toTensor :
    (positions δ).IsStronglyCocartesian
      (show (positions δ).obj X ⟶ FinPtd.of.{u + 1} m from α) (toTensor X α) :=
  isStronglyCocartesian_of_gens (Y := tensorTuple X α) (e := fun _ => Equiv.refl _)
    (value_connectionTensorMap X α) fun j x => tensorDel_universal X.obj (fibre α j) x

/-- Every pointed map out of the positions of a tuple has a strongly coCartesian lift. -/
theorem exists_isStronglyCocartesian (X : ConnectionTuples δ) {i : FinPtd.{u + 1}}
    (f : (positions δ).obj X ⟶ i) :
    ∃ (Y : ConnectionTuples δ) (φ : X ⟶ Y), (positions δ).IsStronglyCocartesian f φ :=
  ⟨_, toTensor X (show X.index ⟶ FinPtd.of.{u} i.card from f),
    isStronglyCocartesian_toTensor X (show X.index ⟶ FinPtd.of.{u} i.card from f)⟩

end DerivedGeometry.ConnectionTuples
