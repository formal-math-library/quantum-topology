import Canon.AlgebraicTopology.Spectrum.Equivariant.Diagram.GSpace
import Mathlib.Topology.Instances.ZMod


open CategoryTheory Limits unitInterval ContAction

namespace HT.Witnesses.AlgebraicTopology.Spectrum.Equivariant.Diagram.GSpace

abbrev C2 : Type := Multiplicative (ZMod 2)

section General

variable {G : Type} [Group G] [TopologicalSpace G]

lemma act_pt (X : Based G) (g : G) : Based.act X g (Based.pt X) = Based.pt X := by
  have h := ConcreteCategory.congr_hom (X.hom.hom.comm g) PUnit.unit
  exact h.symm

lemma act_one (X : Based G) (x : X.right.obj.V) : Based.act X 1 x = x := by
  simp [Based.act, Action.ρ_one]

lemma act_mul (X : Based G) (g h : G) (x : X.right.obj.V) :
    Based.act X (g * h) x = Based.act X g (Based.act X h x) := by
  simp [Based.act, map_mul, End.mul_def]

lemma act_act_inv (X : Based G) (g : G) (x : X.right.obj.V) :
    Based.act X g (Based.act X g⁻¹ x) = x := by
  rw [← act_mul, mul_inv_cancel, act_one]

lemma hom_pt {X Y : Based G} (f : X ⟶ Y) : f.right.hom.hom (Based.pt X) = Based.pt Y :=
  ConcreteCategory.congr_hom (Under.w f) PUnit.unit

lemma hom_act {X Y : Based G} (f : X ⟶ Y) (g : G) (x : X.right.obj.V) :
    f.right.hom.hom (Based.act X g x) = Based.act Y g (f.right.hom.hom x) :=
  ConcreteCategory.congr_hom (f.right.hom.comm g) x

end General


def bot : ClosedSubgroup C2 := ⟨⊥, isClosed_discrete _⟩

noncomputable def freeOrbitPlus : Based.Arrows C2 :=
  ⟨addBasepoint.obj (orbit C2 bot)⟩

theorem freeOrbitPlus_act_ne :
    Based.act freeOrbitPlus.obj (Multiplicative.ofAdd 1)
      (Sum.inl ((QuotientGroup.mk 1 : C2 ⧸ (⊥ : Subgroup C2)), PUnit.unit)) ≠
      Sum.inl ((QuotientGroup.mk 1 : C2 ⧸ (⊥ : Subgroup C2)), PUnit.unit) := by
  intro h
  have h1 := congrArg (fun z => Sum.elim (fun q => q.1) (fun _ => QuotientGroup.mk 1) z) h
  simp only at h1
  change (QuotientGroup.mk (Multiplicative.ofAdd (1 : ZMod 2) * 1) : C2 ⧸ (⊥ : Subgroup C2)) =
    QuotientGroup.mk 1 at h1
  rw [QuotientGroup.eq] at h1
  simp at h1


theorem continuous_sumMapLeft {A B Z : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace Z] :
    Continuous (fun f : C(A, B) =>
      (⟨Sum.map f id, f.continuous.sumMap continuous_id⟩ : C(A ⊕ Z, B ⊕ Z))) := by
  refine ContinuousMap.continuous_compactOpen.2 fun K hK U hU => ?_
  have e : {f : C(A, B) | Set.MapsTo (Sum.map f id) K U} =
      {f : C(A, B) | Set.MapsTo f (Sum.inl ⁻¹' K) (Sum.inl ⁻¹' U)} ∩
        {_f : C(A, B) | Set.MapsTo id (Sum.inr ⁻¹' K : Set Z) (Sum.inr ⁻¹' U)} := by
    ext f
    constructor
    · intro h
      exact ⟨fun a ha => h ha, fun z hz => h hz⟩
    · rintro ⟨h1, h2⟩ (a | z) h
      · exact h1 h
      · exact h2 h
  change IsOpen {f : C(A, B) | Set.MapsTo (Sum.map f id) K U}
  rw [e]
  exact (ContinuousMap.isOpen_setOfPred_mapsTo
      (Topology.IsClosedEmbedding.inl.isCompact_preimage hK) (hU.preimage continuous_inl)).inter
    isOpen_const

def plusMap {G : Type} [Group G] [TopologicalSpace G] {X Y : Based.Arrows G} (f : X ⟶ Y) :
    (⟨addBasepoint.obj X.obj.right⟩ : Based.Arrows G) ⟶ ⟨addBasepoint.obj Y.obj.right⟩ :=
  ⟨⟨Sum.map f.1 id, f.1.continuous.sumMap continuous_id⟩, rfl⟩

noncomputable def plusFunctor : ContinuousGFunctor C2 (Based.Arrows C2) (Based.Arrows C2) where
  obj X := ⟨addBasepoint.obj X.obj.right⟩
  map f := plusMap f
  map_id _ := Subtype.ext <| ContinuousMap.ext fun x => by rcases x with _ | _ <;> rfl
  map_comp _ _ := Subtype.ext <| ContinuousMap.ext fun x => by rcases x with _ | _ <;> rfl
  continuous_map _ _ :=
    ((continuous_sumMapLeft (Z := PUnit)).comp continuous_subtype_val).subtype_mk _
  map_smul _ _ := Subtype.ext <| ContinuousMap.ext fun x => by rcases x with _ | _ <;> rfl

def idFunctor : ContinuousGFunctor C2 (Based.Arrows C2) (Based.Arrows C2) where
  toFunctor := 𝟭 _
  continuous_map _ _ := continuous_id
  map_smul _ _ := rfl

noncomputable def collapse : NaturalGMap plusFunctor idFunctor where
  app X := ⟨⟨Sum.elim id fun _ => Based.pt X.obj, continuous_id.sumElim continuous_const⟩, rfl⟩
  naturality _ _ f := Subtype.ext <| ContinuousMap.ext fun x => by
    rcases x with _ | _
    · rfl
    · exact f.2.symm
  smul_app X g := Subtype.ext <| ContinuousMap.ext fun x => by
    rcases x with x | _
    · exact act_act_inv X.obj g x
    · exact act_pt X.obj g


section Smash

variable {G : Type} [Group G] [TopologicalSpace G]

def smashRel (X K : Based G) (p q : X.right.obj.V × K.right.obj.V) : Prop :=
  (p.1 = Based.pt X ∨ p.2 = Based.pt K) ∧ (q.1 = Based.pt X ∨ q.2 = Based.pt K)

abbrev SmashCarrier (X K : Based G) : Type := Quot (smashRel X K)

def smashFun {X X' K K' : Based G} (f : C(X.right.obj.V, X'.right.obj.V))
    (k : C(K.right.obj.V, K'.right.obj.V)) (hf : f (Based.pt X) = Based.pt X')
    (hk : k (Based.pt K) = Based.pt K') : C(SmashCarrier X K, SmashCarrier X' K') :=
  ⟨Quot.map (Prod.map f k) fun p q ⟨hp, hq⟩ =>
      ⟨by rcases hp with h | h <;> simp [h, hf, hk], by rcases hq with h | h <;> simp [h, hf, hk]⟩,
    continuous_quot_lift _ (continuous_quot_mk.comp (f.continuous.prodMap k.continuous))⟩

variable [DiscreteTopology G]

def smashAction (X K : Based G) : ContAction TopCat.{0} G :=
  ⟨{ V := TopCat.of (SmashCarrier X K)
     ρ := { toFun g := TopCat.ofHom (smashFun (Based.act X g) (Based.act K g) (act_pt X g)
              (act_pt K g))
            map_one' := TopCat.ext fun q => by
              rcases q with ⟨x, k⟩
              change Quot.mk _ (Based.act X 1 x, Based.act K 1 k) = Quot.mk _ (x, k)
              rw [act_one, act_one]
            map_mul' g h := TopCat.ext fun q => by
              rcases q with ⟨x, k⟩
              change Quot.mk _ (Based.act X (g * h) x, Based.act K (g * h) k) =
                Quot.mk _ (Based.act X g (Based.act X h x), Based.act K g (Based.act K h k))
              rw [act_mul, act_mul] } },
    ⟨continuous_prod_of_discrete_left.2 fun g =>
      (smashFun (Based.act X g) (Based.act K g) (act_pt X g) (act_pt K g)).continuous⟩⟩

def smashObj (X K : Based G) : Based G :=
  Under.mk (ObjectProperty.homMk
    ⟨TopCat.ofHom (ContinuousMap.const _ (Quot.mk _ (Based.pt X, Based.pt K) :
      SmashCarrier X K)), fun g => by
        ext u
        change Quot.mk _ (Based.pt X, Based.pt K) =
          (Quot.mk _ (Based.act X g (Based.pt X), Based.act K g (Based.pt K)) : SmashCarrier X K)
        rw [act_pt, act_pt]⟩ : point G ⟶ smashAction X K)

def smashMap {X X' K K' : Based G} (φ : X ⟶ X') (ψ : K ⟶ K') : smashObj X K ⟶ smashObj X' K' :=
  Under.homMk (ObjectProperty.homMk
    ⟨TopCat.ofHom (smashFun φ.right.hom.hom.hom ψ.right.hom.hom.hom (hom_pt φ) (hom_pt ψ)),
      fun g => by
        ext ⟨x, k⟩
        change (Quot.mk _ (φ.right.hom.hom (Based.act X g x), ψ.right.hom.hom (Based.act K g k)) :
          SmashCarrier X' K') = Quot.mk _ (Based.act X' g (φ.right.hom.hom x),
            Based.act K' g (ψ.right.hom.hom k))
        rw [hom_act, hom_act]⟩) (by
    ext u
    change (Quot.mk _ (φ.right.hom.hom (Based.pt X), ψ.right.hom.hom (Based.pt K)) :
      SmashCarrier X' K') = Quot.mk _ (Based.pt X', Based.pt K')
    rw [hom_pt, hom_pt])

lemma smashMap_apply {X X' K K' : Based G} (φ : X ⟶ X') (ψ : K ⟶ K') x k :
    (smashMap φ ψ).right.hom.hom (Quot.mk _ (x, k) : SmashCarrier X K) =
      Quot.mk _ (φ.right.hom.hom x, ψ.right.hom.hom k) := rfl

abbrev S0 : Based G := addBasepoint.obj (point G)

end Smash


abbrev Iplus : Based C2 := addBasepoint.obj (trivial C2 (TopCat.of (ULift.{0} I)))

theorem cylinderEnd_zero_ne_one :
    addBasepoint.map (cylinderEnd C2 0) ≠ addBasepoint.map (cylinderEnd C2 1) := by
  intro h
  have h1 := congrArg (fun f : S0 ⟶ Iplus => f.right.hom.hom (Sum.inl PUnit.unit)) h
  change (Sum.inl (ULift.up 0) : ULift.{0} I ⊕ PUnit.{1}) = Sum.inl (ULift.up 1) at h1
  simp at h1

end HT.Witnesses.AlgebraicTopology.Spectrum.Equivariant.Diagram.GSpace
