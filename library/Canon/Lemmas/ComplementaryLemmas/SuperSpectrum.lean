import Canon.Lemmas.FurtherProofs.MultifusionClassification.Spec.Reconstruction

/-!
# The spectrum of a symmetric fusion category

Over an algebraically closed field of characteristic zero, the spectrum of the representations of a
finite group `G`, with the exchange of tensor factors signed by a central element `u`, is the
classifying space of `G`, on which the parity acts by `u`.  The spectrum of a symmetric multifusion
category is connected if and only if the category is fusion.

## Main results

* `ComplementaryLemmas.SuperSpectrum.exists_mulEquiv_aut`: the automorphisms of a super fibre functor of
  the representations of a finite group.
* `ComplementaryLemmas.SuperSpectrum.isFusion_iff`: fusion categories are those with a connected spectrum.
* `ComplementaryLemmas.SuperSpectrum.finite_aut`: the automorphisms of their super fibre functors.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal TensorCat HigherFusion
open FurtherProofs.EmergentFermions FurtherProofs.MultifusionClassification

universe v u

namespace ComplementaryLemmas.SuperSpectrum

section Representations

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {G : Type u} [Group G] [Finite G]

omit [IsAlgClosed k] [CharZero k] in
/-- Different elements of a group act differently on the spaces of its representations. -/
theorem spaceAct_injective : Function.Injective (spaceAct k : G → _) := fun _ _ e =>
  TannakaDuality.FiniteGroup.equivHom_injective (k := k) (Iso.ext (LaxMonoidalFunctor.hom_ext
    (NatTrans.ext (funext fun X => ObjectProperty.hom_ext _ (congr(($e).app X))))))

/-- A super fibre functor of the representations of a finite group has an automorphism for each
element of the group. -/
theorem exists_injective_iso {u : G} {hu : u ∈ Subgroup.center G} (hu2 : u * u = 1)
    (F : FDRep k G ⥤ (SuperVec k).1) [F.Monoidal] [F.Additive] [F.Linear k]
    (hF : ∀ X Y, μ F X Y ≫ F.map (FDRep.superBraiding u hu X Y) =
      (β_ (F.obj X) (F.obj Y)).hom ≫ μ F Y X) :
    ∃ a : G → (F ≅ F), (∀ g, NatTrans.IsMonoidal (a g).hom) ∧ Function.Injective a := by
  obtain ⟨W, _, _, -, hfull, h⟩ := exists_superSpace k
  obtain ⟨hp, κ, hκ⟩ := h hu2 F hF
  let ρ (g : G) : space k G ≅ space k G :=
    { hom := spaceAct k g
      inv := spaceAct k g⁻¹
      hom_inv_id := by rw [← spaceAct_mul, inv_mul_cancel, spaceAct_one]
      inv_hom_id := by rw [← spaceAct_mul, mul_inv_cancel, spaceAct_one] }
  let ξ (g : G) : F ⋙ W ≅ F ⋙ W := κ ≪≫ ρ g ≪≫ κ.symm
  have hξ (g : G) : NatTrans.IsMonoidal (ξ g).hom := by
    dsimp only [ξ, ρ, Iso.trans_hom, Iso.symm_hom]
    infer_instance
  choose a ha ha' using fun g => exists_monoidal_iso_of_whiskerRight W (ξ g)
    (fun X => hfull _ (by
      rw [← hp]
      exact (ξ g).hom.naturality _))
    fun X => hfull _ (by
      rw [← hp]
      exact (ξ g).inv.naturality _)
  refine ⟨a, ha, fun g h e => spaceAct_injective (k := k) ?_⟩
  have h1 : (ξ g).hom = (ξ h).hom := NatTrans.ext (funext fun X => by rw [← ha', ← ha', e])
  exact (cancel_epi κ.hom).1 ((cancel_mono κ.inv).1 (by simpa [ξ, ρ] using h1))

variable {u : G} [hu : Fact (u ∈ Subgroup.center G)] [hu2 : Fact (u ^ 2 = 1)]

/-- The automorphisms of a super fibre functor of the representations of a finite group are the
elements of the group, and the parity is the central element that signs the exchange of factors. -/
theorem exists_mulEquiv_aut (s : SuperFiberFunctor k (FDRep.Super k G u)) :
    ∃ a : G ≃* Aut s, (a u).hom = SuperFiberFunctor.parityAction.app s := by
  obtain ⟨t, ht⟩ := exists_equivariantization_super s
  have hext {σ τ : s ⟶ s} (h : ∀ X, σ.iso.hom.app X = τ.iso.hom.app X) : σ = τ :=
    SuperFiberFunctor.Hom.ext (Iso.ext (NatTrans.ext (funext h)))
  let f : G →* Aut s := MonoidHom.mk'
    (fun g => (Groupoid.isoEquivHom s s).symm { iso := t.iso g })
    fun g h => Iso.ext (hext (t.act_mul g h))
  have hf : Function.Surjective f := fun τ => (ht τ.hom).imp fun g hg =>
    Iso.ext (hext fun X => (hg X).symm)
  have h (F : FDRep k G ⥤ (SuperVec k).1) (_ : F.Monoidal) (_ : F.Additive) (_ : F.Linear k) hF :=
    exists_injective_iso (hu := hu.out) ((pow_two u).symm.trans hu2.out) F hF
  obtain ⟨a, ha, ha'⟩ := h s.functor s.braided.toMonoidal s.linear.1 s.linear.2 fun X Y =>
    Functor.LaxBraided.braided (F := s.functor) X Y
  have : Finite (Aut s) := Finite.of_surjective f hf
  have hc : Nat.card G ≤ Nat.card (Aut s) := Nat.card_le_card_of_injective
    (fun g => (Groupoid.isoEquivHom s s).symm { iso := a g, isMonoidal := ha g })
    fun g h e => ha' (congrArg (fun σ : Aut s => σ.hom.iso) e)
  exact ⟨MulEquiv.ofBijective f (hf.bijective_of_nat_card_le hc), hext fun X =>
    (t.act_parity X).trans ((Category.comp_id _).symm.trans (Category.id_comp _).symm)⟩

end Representations

section Fusion

variable {k : Type v} [Field k] [IsAlgClosed k] [CharZero k] {E : Type u} [Category.{v} E]
  [MonoidalCategory E] [SymmetricCategory E] [Preadditive E] [Linear k E] [IsMultifusion k E]

/-- A symmetric multifusion category is fusion if and only if its spectrum is connected. -/
theorem isFusion_iff : IsFusion k E ↔ ∃ s : SuperFiberFunctor k E, ∀ t, Nonempty (s ⟶ t) := by
  constructor
  · intro hE
    have : Simple (𝟙_ E) := IsFusion.simple_unit k E
    obtain ⟨s, -, hs, -⟩ := exists_point k (Retract.refl (𝟙_ E))
    refine ⟨s, fun t => hs t fun h => ?_⟩
    have := simple_map_unit t
    refine id_nonzero (t.functor.obj (𝟙_ E)) ?_
    rw [← h]
    simp
  · intro ⟨s, hs⟩
    have hS : IsFusion k (SuperVec k).1 := SuperVec.isFusion k
    have := IsLocallyFinite.hasKernels k (SuperVec k).1
    have (X Y : (SuperVec k).1) : Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom X Y
    have := s.linear.1
    have := simple_map_unit s
    have : Nontrivial (End (𝟙_ E)) := ⟨𝟙 _, 0, fun h => id_nonzero (s.functor.obj (𝟙_ E)) (by
      rw [← s.functor.map_id, h, s.functor.map_zero])⟩
    refine { unit_end := ⟨(algebraMap k (End (𝟙_ E))).injective, fun f => ?_⟩ }
    obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id k (s.functor.map f)
    refine ⟨c, (Algebra.algebraMap_eq_smul_one c).trans (eq_of_forall_map_eq (k := k) fun t => ?_)⟩
    obtain ⟨σ⟩ := hs t
    have := s.linear.2
    rw [← cancel_epi (σ.iso.hom.app (𝟙_ E)), ← σ.iso.hom.naturality, ← σ.iso.hom.naturality, ← hc]
    exact congrArg (· ≫ _) ((s.functor.map_smul c _).trans (congrArg (c • ·) (s.functor.map_id _)))

/-- The automorphism groups of the points of the spectrum of a symmetric fusion category are
finite. -/
theorem finite_aut (hE : IsFusion k E) (s : SuperFiberFunctor k E) : Finite (Aut s) := by
  have : Simple (𝟙_ E) := IsFusion.simple_unit k E
  obtain ⟨G, _, _, u, hu, hu2, Q, _, _, _, _, _, -⟩ := exists_functor_super (Retract.refl (𝟙_ E)) k
  obtain ⟨s₀⟩ := nonempty_superFiberFunctor k u
  obtain ⟨a, -⟩ := exists_mulEquiv_aut s₀
  have : s₀.functor.Additive := s₀.linear.1
  have : Finite (Aut s₀) := Finite.of_equiv _ a.toEquiv
  have hS : IsFusion k (SuperVec k).1 := SuperVec.isFusion k
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := (SuperVec k).1)
  have hQ : RetractPres.Generates Q.obj := fun Y =>
    let i := Q.objObjPreimageIso Y
    ⟨1, fun _ => Q.objPreimage Y, ⟨fun _ => i.inv, fun _ => i.hom, by simp⟩⟩
  let R := SuperFiberFunctor.restrict (k := k) Q
  have : Finite (Aut (R.obj s₀)) := Finite.of_surjective (R.mapAut s₀) fun σ => by
    obtain ⟨τ, hτ⟩ := hQ.exists_natIso (G := s₀.functor) (G' := s₀.functor)
      (fun X => σ.hom.iso.app X) fun {X Y} f => by
        obtain ⟨f, rfl⟩ := Q.map_surjective f
        exact σ.hom.iso.hom.naturality f
    have h : Functor.whiskerLeft Q τ.hom = σ.hom.iso.hom := NatTrans.ext (funext hτ)
    exact ⟨(Groupoid.isoEquivHom s₀ s₀).symm
      { iso := τ, isMonoidal := hQ.isMonoidal τ.hom (h ▸ σ.hom.isMonoidal) },
      Iso.ext (SuperFiberFunctor.Hom.ext (Iso.ext h))⟩
  obtain ⟨p, hp⟩ := isFusion_iff.1 hE
  exact Finite.of_equiv _ ((Groupoid.isoEquivHom _ _).symm
    (inv (hp (R.obj s₀)).some ≫ (hp s).some)).conjAut.toEquiv

end Fusion

end ComplementaryLemmas.SuperSpectrum
