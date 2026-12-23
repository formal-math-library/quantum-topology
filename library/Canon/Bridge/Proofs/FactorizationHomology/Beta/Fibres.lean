/-
Functors on subsets of variables tensor over the fibres.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Beta.Square
import Canon.Bridge.Proofs.FactorizationHomology.Configurations.SubsetTensor

/-!
# Functors on subsets of variables as tensor products over fibres

The functors on subsets of variables that multiply like the tensor product tensor over the fibres
of every map of variables, by their pure tensors; substitution and the functors of one variable
regroup these pure tensors.

## Main results

* `FactorizationHomology.Bridge.SubsetTensor.isFibreTensor`: the fibres of a map.
* `FactorizationHomology.Bridge.SubsetTensor.exists_fibreValue_comp`: composites of maps.
* `FactorizationHomology.Bridge.SubsetTensor.exists_fibreValue_id`: identities.
-/

universe w

open CategoryTheory Limits MonoidalCategory
open Canon (AlgebraicRep affineGroupPoints)
open Canon.AlgebraicRep (listTensor pureTensor)

noncomputable section

namespace FactorizationHomology.Bridge.SubsetTensor

variable {k : Type w} [Field k] {H : Type w} [CommRing H] [HopfAlgebra k H] (T : SubsetTensor k H)
  {l m n : ℕ}

/-- The tensor product over a list is the value at its set. -/
theorem exists_iso_listTensor (x : Fin l → Comod.{w, w, w} k H) :
    ∀ L : List (Fin l), L.Nodup →
      ∃ e : listTensor (fun i => (comodToRep k H).obj (x i)) L ≅
          (comodToRep k H).obj ((T.value L.toFinset).obj x),
        ∀ v : ∀ i, (x i).carrier,
          e.hom.hom (pureTensor (X := fun i => (comodToRep k H).obj (x i)) v L) =
            T.pure x v L.toFinset
  | [], _ => by
    refine ⟨(comodUnitIso k H).symm ≪≫
      ((comodToRep k H).mapIso ((T.empty _ rfl).app x)).symm, fun v => ?_⟩
    refine (injective_toLinearMap ((T.empty ∅ rfl).hom.app x) ?_)
    exact (inv_hom_apply ((T.empty ∅ rfl).app x) (1 : k)).trans (T.empty_pure x v ∅ rfl).symm
  | a :: L, h => by
    obtain ⟨ha, hL⟩ := List.nodup_cons.1 h
    obtain ⟨e, he⟩ := exists_iso_listTensor x L hL
    obtain ⟨c, hc⟩ := Canon.AlgebraicRep.exists_iso_cons
      (fun i => (comodToRep k H).obj (x i)) a L
    have hd : Disjoint ({a} : Finset (Fin l)) L.toFinset := by simpa using ha
    have hu : ({a} : Finset (Fin l)) ∪ L.toFinset = (a :: L).toFinset := by simp
    let s := (T.split _ _ _ hd hu).app x
    refine ⟨c ≪≫ Canon.AlgebraicRep.tensorIso ((comodToRep k H).mapIso ((T.single a).app x).symm)
      e ≪≫ (comodTensorIso k H _ _).symm ≪≫ ((comodToRep k H).mapIso s).symm, fun v => ?_⟩
    refine injective_toLinearMap s.hom ?_
    refine Eq.trans ?_ (T.split_pure x v _ _ _ hd hu).symm
    refine (inv_hom_apply s _).trans ?_
    refine (congrArg (fun z => (comodTensorIso k H _ _).inv.hom ((Canon.AlgebraicRep.tensorIso
      ((comodToRep k H).mapIso ((T.single a).app x).symm) e).hom.hom z)) (hc v)).trans ?_
    refine (congrArg (fun z => Comod.Hom.toLinearMap ((T.single a).inv.app x) (v a) ⊗ₜ[k] z)
      (he v)).trans (congrArg (· ⊗ₜ[k] T.pure x v L.toFinset) ?_)
    exact injective_toLinearMap ((T.single a).hom.app x)
      ((inv_hom_apply ((T.single a).app x) (v a)).trans (T.single_pure x v a).symm)

/-- The values over the fibres of a map of variables. -/
abbrev fibreValue (σ : Fin l → Fin m) :
    (Fin l → Comod.{w, w, w} k H) ⥤ (Fin m → Comod.{w, w, w} k H) :=
  Functor.pi' fun j => T.value (preimageFinset (fun i => some (σ i)) {j})

/-- The pure tensors over the fibres. -/
abbrev fibrePure (σ : Fin l → Fin m) (x : Fin l → Comod.{w, w, w} k H)
    (v : ∀ i, (x i).carrier) (j : Fin m) : ((T.fibreValue σ).obj x j).carrier :=
  T.pure x v (preimageFinset (fun i => some (σ i)) {j})

/-- The values over the fibres tensor over the fibres. -/
theorem isFibreTensor (σ : Fin l → Fin m) :
    IsFibreTensor k H σ (T.fibreValue σ) (T.fibrePure σ) where
  map_pure u v i := T.map_pure u v _
  exists_iso j := by
    classical
    let lf : List {i // σ i = j} := (Finset.univ : Finset {i // σ i = j}).toList
    have hlf : lf.Nodup := Finset.nodup_toList _
    have hmem : ∀ i, i ∈ lf := fun i => Finset.mem_toList.2 (Finset.mem_univ i)
    refine ⟨lf, hlf, hmem, fun x => ?_⟩
    obtain ⟨r, hr⟩ := Canon.AlgebraicRep.exists_iso_reindex
      (fun i => (comodToRep k H).obj (x i)) (Subtype.val : {i // σ i = j} → Fin l) lf
    obtain ⟨e, he⟩ := T.exists_iso_listTensor x (lf.map Subtype.val)
      (hlf.map Subtype.val_injective)
    have hset : (lf.map Subtype.val).toFinset = preimageFinset (fun i => some (σ i)) {j} := by
      ext i
      simp [preimageFinset, hmem]
    have key : ∀ R, (lf.map Subtype.val).toFinset = R →
        ∃ e' : listTensor (fun i : {i // σ i = j} => (comodToRep k H).obj (x i.1)) lf ≅
            (comodToRep k H).obj ((T.value R).obj x),
          ∀ v : ∀ i, (x i).carrier,
            e'.hom.hom (pureTensor (X := fun i : {i // σ i = j} => (comodToRep k H).obj (x i.1))
              (fun i => v i.1) lf) = T.pure x v R := by
      rintro R rfl
      exact ⟨r ≪≫ e, fun v => (congrArg e.hom.hom (hr v)).trans (he v)⟩
    exact key _ hset

/-- The values over the fibres of a composite are the composite of the values over the fibres. -/
theorem exists_fibreValue_comp (σ : Fin l → Fin m) (τ : Fin m → Fin n) :
    ∃ φ : T.fibreValue (τ ∘ σ) ≅ T.fibreValue σ ⋙ T.fibreValue τ,
      ∀ x v j, Comod.Hom.toLinearMap (φ.hom.app x j) (T.fibrePure (τ ∘ σ) x v j) =
        T.fibrePure τ _ (T.fibrePure σ x v) j := by
  let f : Fin l → Option (Fin m) := fun i => some (σ i)
  have hpre : ∀ j : Fin n, preimageFinset f (preimageFinset (fun a => some (τ a)) {j}) =
      preimageFinset (fun i => some ((τ ∘ σ) i)) {j} := fun j => by
    ext i
    simp [preimageFinset, f]
  have key : ∀ (j : Fin n) R, preimageFinset f (preimageFinset (fun a => some (τ a)) {j}) = R →
      ∃ φ : T.value R ≅ T.fibreValue σ ⋙ T.value (preimageFinset (fun a => some (τ a)) {j}),
        ∀ x v, Comod.Hom.toLinearMap (φ.hom.app x) (T.pure x v R) =
          T.pure _ (T.fibrePure σ x v) (preimageFinset (fun a => some (τ a)) {j}) := by
    rintro j R rfl
    exact ⟨T.substitute f _, fun x v => T.substitute_pure f x v _⟩
  choose φ hφ using fun j => key j _ (hpre j)
  exact ⟨NatIso.pi' φ, fun x v j => hφ j x v⟩

/-- The values over the fibres of the identity are the variables. -/
theorem exists_fibreValue_id :
    ∃ υ : T.fibreValue (id : Fin l → Fin l) ≅ 𝟭 _,
      ∀ x v j, Comod.Hom.toLinearMap (υ.hom.app x j) (T.fibrePure id x v j) = v j := by
  have key : ∀ (j : Fin l) R, R = {j} →
      ∃ υ : T.value R ≅ Pi.eval (fun _ => Comod.{w, w, w} k H) j,
        ∀ x v, Comod.Hom.toLinearMap (υ.hom.app x) (T.pure x v R) = v j := by
    rintro j R rfl
    exact ⟨T.single j, fun x v => T.single_pure x v j⟩
  choose υ hυ using fun j => key j (preimageFinset (fun i => some (id i)) {j})
    (by ext i; simp [preimageFinset])
  exact ⟨NatIso.pi' υ, fun x v j => hυ j x v⟩

end FactorizationHomology.Bridge.SubsetTensor

end
