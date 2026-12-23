/-
Morphisms that keep some members act bijectively on transformations of functors of these members.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.Subfamily
import Canon.Bridge.Proofs.FactorizationHomology.Families.Tuples
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedMember
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedReplace

/-!
# Keeping some members

* `FactorizationHomology.Bridge.bijective_whiskerLeft_of_essSurj`: composition with a full and
  essentially surjective functor is bijective on transformations.
* `FamPseudoOn.bijective_whiskerLeft_keep`: so is composition with the functor of a morphism that
  keeps some members, on transformations of functors of these members.
-/

open CategoryTheory InfinityCat InfinityCat.OperadicNerve Set

noncomputable section

namespace FactorizationHomology.Bridge

universe w

/-- Composition with a full and essentially surjective functor is bijective on transformations. -/
theorem bijective_whiskerLeft_of_essSurj {A B C : Type*} [Category A] [Category B] [Category C]
    (P : A ⥤ B) [P.Full] [P.EssSurj] (G G' : B ⥤ C) :
    Function.Bijective fun η : G ⟶ G' => Functor.whiskerLeft P η := by
  let i (y : B) := P.objObjPreimageIso y
  refine ⟨fun η η' h => NatTrans.ext (funext fun y => ?_), fun θ => ?_⟩
  · rw [← cancel_epi (G.map (i y).hom), η.naturality, η'.naturality]
    exact congrArg (· ≫ _) (NatTrans.congr_app h _)
  · refine ⟨{ app := fun y => G.map (i y).inv ≫ θ.app _ ≫ G'.map (i y).hom
              naturality := fun y y' u => ?_ }, NatTrans.ext (funext fun x => ?_)⟩
    · obtain ⟨v, hv⟩ := P.map_surjective ((i y).hom ≫ u ≫ (i y').inv)
      have hn : G.map (P.map v) ≫ θ.app _ = θ.app _ ≫ G'.map (P.map v) := θ.naturality v
      rw [hv] at hn
      rw [← cancel_epi (G.map (i y).hom), ← cancel_mono (G'.map (i y').inv)]
      simpa using hn
    · obtain ⟨v, hv⟩ := P.map_surjective (i (P.obj x)).hom
      have hn : G.map (P.map v) ≫ θ.app _ = θ.app _ ≫ G'.map (P.map v) := θ.naturality v
      change G.map (i (P.obj x)).inv ≫ θ.app _ ≫ G'.map (i (P.obj x)).hom = θ.app x
      rw [← cancel_epi (G.map (i (P.obj x)).hom), ← hv, hn]
      simp [hv]

namespace FamPseudoOn

open PrTensor PrTensor.PrOp.Fam

variable {k : Type w} [CommRing k]
  {V : FamPseudoOn k coveringClass.{w + 1} MarkedPointSurface.IsDiskUnion}

/-- An identification of unions of marked discs acts as an equivalence. -/
theorem isEquivalence_discsFunctor_map {K M : {X : CoveredSurface.{w + 1} // IsMarkedDiscs X}}
    (q : K.1 ⟶ M.1) (e : K.1.marked = M.1.marked) (hq : q.1 = eqToHom e) :
    (((V.discsFunctor).map K M).obj ⟨q⟩).IsEquivalence := by
  obtain ⟨⟨A⟩, hA⟩ := K
  obtain ⟨⟨B⟩, hB⟩ := M
  cases e
  obtain rfl : q = 𝟙 _ := Subtype.ext hq
  rw [(V.isStrictId_markedFunctor (R := IsMarkedDiscs) fun _ h => h).map_id]
  infer_instance

variable (hV : V.HasMarkedProjections)
  {D' D : coveringClass.{w + 1}.In MarkedPointSurface.IsDiskUnion} {q : Fin D.1.fam.1 → Prop}
  (a : D'.1 ⟶ D.1)

include hV in
/-- Composition with a morphism that keeps the members of two functors of some members is
bijective on their transformations. -/
theorem bijective_whiskerLeft_keep (ha : KeepsMembers q a) {E : Pr.{w, w, w + 1} k}
    {Φ Ψ : (V.obj D).total ⥤ E.carrier} (hΦ : IsMultiOn q Φ) (hΨ : IsMultiOn q Ψ) :
    Function.Bijective fun η : Φ ⟶ Ψ =>
      Functor.whiskerLeft ((V.diskFunctor.map D' D).obj ⟨a⟩) η := by
  obtain ⟨Φ₀, ⟨i⟩⟩ := hΦ.exists_iso_comap
  obtain ⟨Ψ₀, ⟨i'⟩⟩ := hΨ.exists_iso_comap
  let L := (V.diskFunctor.map D' D).obj ⟨a⟩
  let c := Pi.comap (fun i => (V.obj D).cat i) (Subtype.val (p := q))
  choose σ h hu e he using fun i : {i // q i} => ha i.1 i.2
  choose f hf using fun i : {i // q i} => exists_memberMap a (h i) (hu i)
  let Q (i : {i // q i}) :=
    ((V.discsFunctor).map (discMember D' (σ i)) (discMember D i.1)).obj ⟨f i⟩
  have hQ : ∀ i, (Q i).IsEquivalence := fun i =>
    isEquivalence_discsFunctor_map (V := V) (K := discMember D' (σ i)) (M := discMember D i.1)
      (f i) (e i) ((hf i).trans (he i))
  have hσ : Function.Injective σ := fun i j hij =>
    Subtype.ext (Option.some_injective _ ((h i).symm.trans ((congrArg _ hij).trans (h j))))
  let P := Pi.comap (fun i => (V.obj D').cat i) σ ⋙ Functor.pi Q
  have : (Pi.comap (fun i => (V.obj D').cat i) σ).Full :=
    full_comap (A := fun i => (V.obj D').cat i) hσ
  have hsurj := surjective_comap (A := fun i => (V.obj D').cat i) hσ
    fun i => nonempty_carrier (V.value (D'.1.fam.2 i) (D'.2 i))
  have : (Pi.comap (fun i => (V.obj D').cat i) σ).EssSurj :=
    ⟨fun y => ⟨(hsurj y).choose, ⟨eqToIso (hsurj y).choose_spec⟩⟩⟩
  have hπ : (Functor.pi Q).IsEquivalence := inferInstance
  have hπf := hπ.full
  have hπe := hπ.essSurj
  have : P.Full := @Functor.Full.comp _ _ _ _ _ _ (Pi.comap (fun i => (V.obj D').cat i) σ) (Functor.pi Q) _ hπf
  have : P.EssSurj :=
    @Functor.essSurj_comp _ _ _ _ _ _ (Pi.comap (fun i => (V.obj D').cat i) σ) (Functor.pi Q) _ hπe
  let ε : P ≅ L ⋙ c := NatIso.pi' fun i => (memberCoord hV a (f i)
    (comp_inertTo a (h i) (hu i) (f i) (hf i))).symm
  have : c.Full := full_comap (A := fun i => (V.obj D).cat i) Subtype.val_injective
  have hc : Function.Bijective fun η : Φ₀ ⟶ Ψ₀ => Functor.whiskerLeft c η :=
    bijective_whiskerLeft_of_full c (surjective_comap (A := fun i => (V.obj D).cat i)
      Subtype.val_injective fun i => nonempty_carrier (V.value (D.1.fam.2 i) (D.2 i))) Φ₀ Ψ₀
  have hLc : Function.Bijective fun η : Φ₀ ⟶ Ψ₀ => Functor.whiskerLeft (L ⋙ c) η :=
    bijective_whiskerLeft_of_iso ε (bijective_whiskerLeft_of_essSurj P Φ₀ Ψ₀)
  refine ⟨fun η η' hη => ?_, fun θ => ?_⟩
  · obtain ⟨ν, hν⟩ := hc.2 (i.hom ≫ η ≫ i'.inv)
    obtain ⟨ν', hν'⟩ := hc.2 (i.hom ≫ η' ≫ i'.inv)
    obtain rfl : ν = ν' := hLc.1 (NatTrans.ext (funext fun x =>
      (NatTrans.congr_app hν (L.obj x)).trans
        ((congrArg (fun t => i.hom.app _ ≫ t ≫ i'.inv.app _) (NatTrans.congr_app hη x)).trans
          (NatTrans.congr_app hν' (L.obj x)).symm)))
    exact (cancel_mono i'.inv).1 ((cancel_epi i.hom).1 (hν.symm.trans hν'))
  · obtain ⟨ν, hν⟩ := hLc.2
      (Functor.whiskerLeft L i.hom ≫ θ ≫ Functor.whiskerLeft L i'.inv)
    refine ⟨i.inv ≫ Functor.whiskerLeft c ν ≫ i'.hom, NatTrans.ext (funext fun x => ?_)⟩
    change i.inv.app _ ≫ ν.app (c.obj (L.obj x)) ≫ i'.hom.app _ = θ.app x
    rw [show ν.app (c.obj (L.obj x)) = _ from NatTrans.congr_app hν x]
    exact conj_cancel (i.app (L.obj x)) (i'.app (L.obj x)) (θ.app x)
where
  conj_cancel {A : Type (w + 1)} [Category.{w} A] {x x' y y' : A} (u : x' ≅ x) (u' : y' ≅ y)
      (t : x ⟶ y) : u.inv ≫ (u.hom ≫ t ≫ u'.inv) ≫ u'.hom = t := by
    simp

end FamPseudoOn

end FactorizationHomology.Bridge

end
