import Canon.ClassicalLanglands.Picard.Rigidified
import Canon.Lemmas.ClassicalLanglands.Connection.FrameConnection
import Canon.Lemmas.ClassicalLanglands.Connection.TensorFamily

/-!
# Families of line bundles with connection and rigidified line bundles

A family over `T` is a rigidified line bundle on `A × T` with a connection. A map of sheaves
commuting with the operators of an invariant frame is horizontal, so every family has a pullback
along every map of the bases, with the pulled back rigidified line bundle underneath, and two
pullbacks along one map differ by a map over the identity.

## Main results

* `ClassicalLanglands.InvariantFrame.isHorizontal_of_frameAct`: horizontality on the frame.
* `ClassicalLanglands.ConnectionLineBundle.nonempty_hom_of_iso`: maps from isomorphisms.
* `ClassicalLanglands.ConnectionLineBundle.exists_hom`: pullbacks exist.
* `ClassicalLanglands.ConnectionLineBundle.Hom.nonempty_hom_id`,
  `ClassicalLanglands.ConnectionLineBundle.Hom.nonempty_hom_of_comp`: they are unique.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Opposite
  TopologicalSpace DerivedGeometry

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {P Q S T : Scheme.{u}}

/-- Pulling a function back along a composite, on the preimage of an open. -/
theorem app_appLE_of_comp {X Y Z : Scheme.{u}} (g : Z ⟶ Y) (p : Y ⟶ X) {p' : Z ⟶ X}
    (e : g ≫ p = p') {U : X.Opens} {V : Y.Opens} (h : V ≤ p ⁻¹ᵁ U) (h' : g ⁻¹ᵁ V ≤ p' ⁻¹ᵁ U)
    (a : Γ(X, U)) : g.app V (p.appLE U V h a) = p'.appLE U (g ⁻¹ᵁ V) h' a := by
  subst e
  rw [Scheme.Hom.app_eq_appLE g, ← ConcreteCategory.comp_apply, Scheme.Hom.appLE_comp_appLE]

/-- A map out of a pullback carries one trivialisation to a pulled back one exactly when its
adjoint carries the sections to those with pulled back values. -/
theorem pullback_map_comp_eq_pullbackTrivialisation_iff {s : S ⟶ P} {s' : T ⟶ Q} {m : Q ⟶ P}
    {f : T ⟶ S} (h : s' ≫ m = f ≫ s) {L : P.Modules} {L' : Q.Modules}
    (α : (pullback s).obj L ≅ SheafOfModules.unit S.ringCatSheaf)
    (α' : (pullback s').obj L' ≅ SheafOfModules.unit T.ringCatSheaf)
    (a : (pullback m).obj L ⟶ L')
    (hle : ∀ V : P.Opens, s' ⁻¹ᵁ m ⁻¹ᵁ V ≤ f ⁻¹ᵁ s ⁻¹ᵁ V) :
    (pullback s').map a ≫ α'.hom = (pullbackTrivialisation h α).hom ↔
      ∀ (V : P.Opens) (x : Γ(L, V)),
        (pushApp s' ((pullbackPushforwardAdjunction s').homEquiv _ _ α'.hom) (m ⁻¹ᵁ V)
          (pushApp m ((pullbackPushforwardAdjunction m).homEquiv _ _ a) V x) : Γ(T, _)) =
          f.appLE (s ⁻¹ᵁ V) _ (hle V)
            (pushApp s ((pullbackPushforwardAdjunction s).homEquiv _ _ α.hom) V x : Γ(S, _)) := by
  let ρ := (pullbackPushforwardAdjunction s).homEquiv L _ α.hom
  let ρ' := (pullbackPushforwardAdjunction s').homEquiv L' _ α'.hom
  let φ := (pullbackPushforwardAdjunction m).homEquiv L L' a
  let R := ρ ≫ (pushforward s).map (unitToPushforward f) ≫ (pushforwardComp f s).hom.app _ ≫
    (pushforwardCongr h).inv.app _ ≫ (pushforwardComp s' m).inv.app _
  have hR : ∀ (V : P.Opens) (x : Γ(L, V)), ((R.app V).hom x : Γ(T, _)) =
      f.appLE (s ⁻¹ᵁ V) _ (hle V) (pushApp s ρ V x : Γ(S, _)) := fun V x => by
    simp [R, Scheme.Hom.appLE, pushApp]
    rfl
  have hl : (pullbackPushforwardAdjunction m).homEquiv L _
      ((pullbackPushforwardAdjunction s').homEquiv _ _ ((pullback s').map a ≫ α'.hom)) =
      φ ≫ (pushforward m).map ρ' :=
    (congrArg _ (Adjunction.homEquiv_naturality_left _ _ _)).trans
      (Adjunction.homEquiv_naturality_right _ _ _)
  constructor
  · intro e V x
    have e' : φ ≫ (pushforward m).map ρ' = R := by
      rw [← hl, e]
      exact homEquiv_pullbackTrivialisation h α
    exact (congrArg (fun q => (Hom.app q V).hom x) e').trans (hR V x)
  · intro e
    refine hom_ext_homEquiv (hl.trans (Eq.trans ?_ (homEquiv_pullbackTrivialisation h α).symm))
    ext V x
    exact (e V x).trans (hR V x).symm

end AlgebraicGeometry.Scheme.Modules

namespace ClassicalLanglands

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Scheme.Modules

attribute [local instance] sectionsAlgebra

namespace InvariantFrame

variable {k : Type u} [Field k] {A : Over (Spec (CommRingCat.of k))} [GrpObj A]
  (F : InvariantFrame A) {T T' : Over (Spec (CommRingCat.of k))}

set_option maxHeartbeats 1000000 in
-- morphisms into a product are slow to unify
/-- A map commuting with the operators along the frame is horizontal. -/
theorem isHorizontal_of_frameAct {g : T' ⟶ T} {N : (A ⊗ T).left.Modules}
    {N' : (A ⊗ T').left.Modules} {C : ConnectionAlong (fst A T) (snd A T) N}
    {C' : ConnectionAlong (fst A T') (snd A T') N'}
    {φ : N ⟶ (Scheme.Modules.pushforward (A ◁ g).left).obj N'}
    (h : ∀ i (W : (A ⊗ T).left.Opens) (s : Γ(N, W)),
      pushApp (A ◁ g).left φ W (F.frameAct C i W s) =
        F.frameAct C' i ((A ◁ g).left ⁻¹ᵁ W) (pushApp (A ◁ g).left φ W s)) :
    IsHorizontal C C' (A ◁ g) (whiskerLeft_fst A g) φ := by
  refine ⟨⟨g, whiskerLeft_snd A g⟩, fun U V hV P s => ?_⟩
  let G := (A ◁ g).left
  have hV' : G ⁻¹ᵁ V ≤ (fst A T').left ⁻¹ᵁ U := by
    rw [← whiskerLeft_fst A g]
    exact G.preimage_mono hV
  change pushApp G φ V (C.act hV P s) = C'.act hV' P (pushApp G φ V s)
  let θ : vectorFields A U →+ Γ(N', G ⁻¹ᵁ V) :=
    (pushApp G φ V).comp ((AddMonoidHom.eval s).comp (C.act hV))
  let θ' : vectorFields A U →+ Γ(N', G ⁻¹ᵁ V) :=
    (AddMonoidHom.eval (pushApp G φ V s)).comp (C'.act hV')
  change θ P = θ' P
  refine (congrArg θ (F.sum_coord U P).symm).trans
    (Eq.trans ?_ (congrArg θ' (F.sum_coord U P)))
  refine (map_sum θ _ _).trans (Eq.trans ?_ (map_sum θ' _ _).symm)
  refine Finset.sum_congr rfl fun i _ => ?_
  refine (congrArg (pushApp G φ V) (C.act_smul hV _ (F.fieldOn U i) s)).trans
    ((app_smul_pushforward G φ _ _).trans (Eq.trans ?_
      (C'.act_smul hV' _ (F.fieldOn U i) (pushApp G φ V s)).symm))
  refine congrArg₂ (fun (x : Γ((A ⊗ T').left, G ⁻¹ᵁ V)) (y : Γ(N', G ⁻¹ᵁ V)) => x • y) ?_ ?_
  · exact app_appLE_of_comp G (fst A T).left
      (congrArg CommaMorphism.left (whiskerLeft_fst A g)) hV hV' _
  · exact (congrArg (pushApp G φ V) (C.act_restrict le_top hV (F.field i) s)).trans
      ((h i V s).trans (C'.act_restrict le_top hV' (F.field i) _).symm)

end InvariantFrame

namespace ConnectionLineBundle

section Rigidified

variable {k : Type u} [CommRing k] {A T T' : Over (Spec (CommRingCat.of k))} [GrpObj A]

/-- The rigidified line bundle under a family. -/
def toRigidified (L : ConnectionLineBundle A T) : RigidifiedLineBundle η[A] T where
  bundle := ⟨L.obj, L.isInvertible⟩
  rigidification :=
    @asIso _ _ _ _ (((pullbackPushforwardAdjunction (zeroSection A T).left).homEquiv _ _).symm
      L.rigidification) L.isIso_rigidification

/-- A rigidified line bundle with a connection as a family. -/
def ofRigidified (R : RigidifiedLineBundle η[A] T)
    (C : ConnectionAlong (fst A T) (snd A T) R.bundle.1) : ConnectionLineBundle A T where
  obj := R.bundle.1
  isInvertible := R.bundle.2
  connection := C
  rigidification :=
    (pullbackPushforwardAdjunction (zeroSection A T).left).homEquiv _ _ R.rigidification.hom
  isIso_rigidification := by
    rw [Equiv.symm_apply_apply]
    infer_instance

/-- The rigidified line bundle under the family of a rigidified line bundle. -/
theorem isomorphic_toRigidified_ofRigidified (R : RigidifiedLineBundle η[A] T)
    (C : ConnectionAlong (fst A T) (snd A T) R.bundle.1) :
    (ofRigidified R C).toRigidified.Isomorphic R := by
  refine ⟨Iso.refl _, ?_⟩
  rw [Iso.refl_hom, CategoryTheory.Functor.map_id]
  exact (Category.id_comp _).trans (Equiv.symm_apply_apply _ _).symm

/-- A family is the family of its rigidified line bundle and its connection. -/
theorem ofRigidified_toRigidified (L : ConnectionLineBundle A T) :
    ofRigidified L.toRigidified L.connection = L := by
  obtain ⟨N, hN, C, ρ, hρ⟩ := L
  simp [ofRigidified, toRigidified]

/-- The trivialisation of a family at the identity is the adjoint of that of the rigidified line
bundle. -/
theorem homEquiv_toRigidified (L : ConnectionLineBundle A T) :
    (pullbackPushforwardAdjunction (zeroSection A T).left).homEquiv _ _
      L.toRigidified.rigidification.hom = L.rigidification :=
  Equiv.apply_symm_apply _ _

/-- A map of sheaves out of a pullback respects the rigidifications exactly when its adjoint
commutes with the trivialisations at the identity. -/
theorem map_atZero_iff (L : ConnectionLineBundle A T) (L' : ConnectionLineBundle A T')
    (g : T' ⟶ T) (a : (Scheme.Modules.pullback (A ◁ g).left).obj L.obj ⟶ L'.obj) :
    (Scheme.Modules.pullback (sectionAlong η[A] T').left).map a ≫
        L'.toRigidified.rigidification.hom = (L.toRigidified.pullback g).rigidification.hom ↔
      ∀ (V : (A ⊗ T).left.Opens) (s : Γ(L.obj, V)),
        L'.atZero ((A ◁ g).left ⁻¹ᵁ V) (pushApp (A ◁ g).left
          ((pullbackPushforwardAdjunction (A ◁ g).left).homEquiv _ _ a) V s) =
          pullSection g (preimage_zeroSection g V) (L.atZero V s) := by
  refine (pullback_map_comp_eq_pullbackTrivialisation_iff (sectionAlong_naturality η[A] g)
    L.toRigidified.rigidification L'.toRigidified.rigidification a
    fun V => preimage_zeroSection g V).trans ?_
  refine forall_congr' fun V => forall_congr' fun s => ?_
  refine iff_of_eq (congrArg₂ (· = ·) ?_ ?_)
  · exact congrArg (fun ρ => pushApp (zeroSection A T').left ρ ((A ◁ g).left ⁻¹ᵁ V)
      (pushApp (A ◁ g).left ((pullbackPushforwardAdjunction (A ◁ g).left).homEquiv _ _ a) V s))
      (homEquiv_toRigidified L')
  · exact congrArg (fun ρ : L.obj ⟶ (Scheme.Modules.pushforward (zeroSection A T).left).obj
      (SheafOfModules.unit T.left.ringCatSheaf) => pullSection g (preimage_zeroSection g V)
      (pushApp (zeroSection A T).left ρ V s : Γ(T.left, _))) (homEquiv_toRigidified L)

/-- The underlying rigidified line bundle of a pullback is the pulled back one. -/
theorem Hom.isomorphic {g : T' ⟶ T} {L : ConnectionLineBundle A T}
    {L' : ConnectionLineBundle A T'} (f : Hom g L L') :
    (L.toRigidified.pullback g).Isomorphic L'.toRigidified := by
  refine ⟨@asIso _ _ _ _ (((pullbackPushforwardAdjunction (A ◁ g).left).homEquiv _ _).symm f.map)
    f.isIso_map,
    (map_atZero_iff L L' g _).2 fun V s => ?_⟩
  exact (congrArg (fun φ => L'.atZero ((A ◁ g).left ⁻¹ᵁ V) (pushApp (A ◁ g).left φ V s))
    (Equiv.apply_symm_apply _ f.map)).trans (f.map_atZero V s)

end Rigidified

variable {k : Type u} [Field k] {A : Over (Spec (CommRingCat.of k))} [GrpObj A]
  (F : InvariantFrame A) {T T' T'' : Over (Spec (CommRingCat.of k))}

set_option maxHeartbeats 1000000 in
-- morphisms into a product are slow to unify
include F in
/-- An isomorphism from a pullback which respects the rigidifications and commutes with the
operators along the frame gives a map of families. -/
theorem nonempty_hom_of_iso {g : T' ⟶ T} {L : ConnectionLineBundle A T}
    {L' : ConnectionLineBundle A T'}
    (e : (Scheme.Modules.pullback (A ◁ g).left).obj L.obj ≅ L'.obj)
    (hrig : (Scheme.Modules.pullback (sectionAlong η[A] T').left).map e.hom ≫
        L'.toRigidified.rigidification.hom = (L.toRigidified.pullback g).rigidification.hom)
    (hF : ∀ i (W : (A ⊗ T).left.Opens) (s : Γ(L.obj, W)),
      pushApp (A ◁ g).left ((pullbackPushforwardAdjunction (A ◁ g).left).homEquiv _ _ e.hom) W
          (F.frameAct L.connection i W s) =
        F.frameAct L'.connection i ((A ◁ g).left ⁻¹ᵁ W) (pushApp (A ◁ g).left
          ((pullbackPushforwardAdjunction (A ◁ g).left).homEquiv _ _ e.hom) W s)) :
    Nonempty (Hom g L L') :=
  ⟨⟨(pullbackPushforwardAdjunction (A ◁ g).left).homEquiv _ _ e.hom,
    by rw [Equiv.symm_apply_apply]; infer_instance, F.isHorizontal_of_frameAct hF,
    (map_atZero_iff L L' g e.hom).1 hrig⟩⟩

set_option maxHeartbeats 4000000 in
-- morphisms into a product are slow to unify
include F in
/-- Every family has a pullback along every map of the bases. -/
theorem exists_hom [IsCommMonObj A] (g : T' ⟶ T) (L : ConnectionLineBundle A T) :
    ∃ L' : ConnectionLineBundle A T', Nonempty (Hom g L L') := by
  let G := (A ◁ g).left
  let N' := (Scheme.Modules.pullback G).obj L.obj
  let φ : L.obj ⟶ (Scheme.Modules.pushforward G).obj N' :=
    (pullbackPushforwardAdjunction G).homEquiv _ _ (𝟙 N')
  have hφ : IsIso (((pullbackPushforwardAdjunction G).homEquiv L.obj N').symm φ) := by
    simp only [φ, Equiv.symm_apply_apply]
    infer_instance
  have hN' : N'.IsInvertible := (L.toRigidified.pullback g).bundle.2
  have ha := fun i => existsUnique_derivative_pullback (g := G) (φ := φ) L.isInvertible
    (isSheafDerivation_globalDerivation (F.lift T' i))
    ((F.isLiftedField_lift T i).app_whiskerLeft (F.isLiftedField_lift T' i) g)
    (F.isDerivativeAlong_frameAct L.connection i)
  choose a ha using fun i => (ha i).exists
  obtain ⟨C', hC', -⟩ := F.existsUnique_connection a (fun i => (ha i).1) fun i j W s =>
    derivative_comm_of_horizontal (g := G) (φ := φ) L.isInvertible hN'
      ((F.isLiftedField_lift T' i).comm (F.isLiftedField_lift T' j) (F.bracket_eq_zero i j))
      (ha i).1 (ha j).1 (ha i).2 (ha j).2 (F.frameAct_comm L.connection i j) W s
  refine ⟨ofRigidified (L.toRigidified.pullback g) C', nonempty_hom_of_iso F (Iso.refl _) ?_
    fun i W s => ?_⟩
  · rw [Iso.refl_hom, CategoryTheory.Functor.map_id]
    exact (Category.id_comp _).trans (Equiv.symm_apply_apply _ _)
  · change pushApp G φ W (F.frameAct L.connection i W s) =
      F.frameAct C' i (G ⁻¹ᵁ W) (pushApp G φ W s)
    rw [hC' i]
    exact (ha i).2 W s

set_option maxHeartbeats 1000000 in
-- morphisms into a product are slow to unify
include F in
/-- An isomorphism of sheaves compatible with the operators along the frame and with the
trivialisations at the identity gives a map over the identity. -/
theorem nonempty_hom_id_of_iso {M M' : ConnectionLineBundle A T} (e : M.obj ≅ M'.obj)
    (hF : ∀ i (W : (A ⊗ T).left.Opens) (s : Γ(M.obj, W)),
      (e.hom.app W).hom (F.frameAct M.connection i W s) =
        F.frameAct M'.connection i W ((e.hom.app W).hom s))
    (h0 : e.hom ≫ M'.rigidification = M.rigidification) :
    Nonempty (Hom (𝟙 T) M M') := by
  obtain ⟨f⟩ := nonempty_hom_self M'
  let G := (A ◁ 𝟙 T).left
  refine ⟨⟨e.hom ≫ f.map, ?_, F.isHorizontal_of_frameAct fun i W s => ?_, fun V s => ?_⟩⟩
  · have := f.isIso_map
    rw [Adjunction.homEquiv_naturality_left_symm]
    infer_instance
  · refine (congrArg (fun x : Γ(M'.obj, W) => pushApp G f.map W x) (hF i W s)).trans ?_
    exact f.isHorizontal.2 ⊤ W _ (F.field i) _
  · refine (f.map_atZero V _).trans (congrArg (pullSection (𝟙 T) _) ?_)
    exact congrArg (fun q => (Scheme.Modules.Hom.app q V).hom s) h0

set_option maxHeartbeats 4000000 in
-- morphisms into a product are slow to unify
include F in
/-- Two pullbacks along one map differ by a map over the identity. -/
theorem Hom.nonempty_hom_id {g : T' ⟶ T} {L : ConnectionLineBundle A T}
    {M M' : ConnectionLineBundle A T'} (f : Hom g L M) (f' : Hom g L M') :
    Nonempty (Hom (𝟙 T') M M') := by
  let G := (A ◁ g).left
  have := f.isIso_map
  have := f'.isIso_map
  let u := ((pullbackPushforwardAdjunction G).homEquiv _ _).symm f.map
  let u' := ((pullbackPushforwardAdjunction G).homEquiv _ _).symm f'.map
  let e : M.obj ≅ M'.obj := (asIso u).symm ≪≫ asIso u'
  have hue : u ≫ e.hom = u' := by simp [e]
  have hfe : f.map ≫ (Scheme.Modules.pushforward G).map e.hom = f'.map := by
    have h := congrArg ((pullbackPushforwardAdjunction G).homEquiv _ _) hue
    simp only [u, u', Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply] at h
    exact h
  have happ : ∀ W (s : Γ(L.obj, W)),
      (e.hom.app (G ⁻¹ᵁ W)).hom (pushApp G f.map W s) = pushApp G f'.map W s := fun W s =>
    congrArg (fun q => ((Scheme.Modules.Hom.app q W).hom s : Γ(M'.obj, G ⁻¹ᵁ W))) hfe
  refine nonempty_hom_id_of_iso F e (fun i => ?_) ?_
  · let a := F.frameAct M.connection i
    let a' := F.frameAct M'.connection i
    let b : ∀ W, Γ(M'.obj, W) →+ Γ(M'.obj, W) := fun W =>
      ((e.hom.app W).hom : Γ(M.obj, W) →+ Γ(M'.obj, W)).comp
        ((a W).comp ((e.inv.app W).hom : Γ(M'.obj, W) →+ Γ(M.obj, W)))
    have ha := F.isDerivativeAlong_frameAct M.connection i
    have hinv : ∀ W (s : Γ(M.obj, W)), (e.inv.app W).hom ((e.hom.app W).hom s) = s := fun W s =>
      congrArg (fun q => ((Scheme.Modules.Hom.app q W).hom s : Γ(M.obj, W))) e.hom_inv_id
    have hhom : ∀ W (s : Γ(M'.obj, W)), (e.hom.app W).hom ((e.inv.app W).hom s) = s := fun W s =>
      congrArg (fun q => ((Scheme.Modules.Hom.app q W).hom s : Γ(M'.obj, W))) e.inv_hom_id
    have hres : ∀ {N N' : (A ⊗ T').left.Modules} (ψ : N ⟶ N') {W W' : (A ⊗ T').left.Opens}
        (h : W' ≤ W) (s : Γ(N, W)), N'.res h ((ψ.app W).hom s) = (ψ.app W').hom (N.res h s) :=
      fun ψ W W' h s =>
        (ConcreteCategory.congr_hom (ψ.mapPresheaf.naturality (homOfLE h).op) s).symm
    have hb : IsDerivativeAlong (globalDerivation (F.lift T' i)) M'.obj b := by
      refine ⟨fun {W W'} h s => ?_, fun W r s => ?_⟩
      · change M'.obj.res h ((e.hom.app W).hom (a W ((e.inv.app W).hom s))) =
          (e.hom.app W').hom (a W' ((e.inv.app W').hom (M'.obj.res h s)))
        rw [hres, ha.res, hres]
      · change (e.hom.app W).hom (a W ((e.inv.app W).hom (r • s))) =
          globalDerivation (F.lift T' i) W r • s +
            r • (e.hom.app W).hom (a W ((e.inv.app W).hom s))
        rw [Scheme.Modules.Hom.app_smul, ha.smul, map_add, Scheme.Modules.Hom.app_smul,
          Scheme.Modules.Hom.app_smul, hhom]
    have key : b = a' := (existsUnique_derivative_pullback (g := G) (φ := f'.map) L.isInvertible
      (isSheafDerivation_globalDerivation (F.lift T' i))
      ((F.isLiftedField_lift T i).app_whiskerLeft (F.isLiftedField_lift T' i) g)
      (F.isDerivativeAlong_frameAct L.connection i)).unique
      ⟨hb, fun W s => by
        change _ = (e.hom.app _).hom (a _ ((e.inv.app _).hom (pushApp G f'.map W s)))
        rw [← happ W s, hinv, ← happ]
        exact congrArg (fun x => (e.hom.app (G ⁻¹ᵁ W)).hom x)
          (f.isHorizontal.2 ⊤ W _ (F.field i) s)⟩
      ⟨F.isDerivativeAlong_frameAct M'.connection i,
        fun W s => f'.isHorizontal.2 ⊤ W _ (F.field i) s⟩
    intro W s
    refine Eq.trans ?_ (DFunLike.congr_fun (congrFun key W) ((e.hom.app W).hom s))
    exact congrArg (fun x => (e.hom.app W).hom (a W x)) (hinv W s).symm
  · have hM := (map_atZero_iff L M g u).2 fun V s => by
      rw [Equiv.apply_symm_apply]
      exact f.map_atZero V s
    have hM' := (map_atZero_iff L M' g u').2 fun V s => by
      rw [Equiv.apply_symm_apply]
      exact f'.map_atZero V s
    have := @IsIso.epi_of_iso _ _ _ _ _
      (Functor.map_isIso (Scheme.Modules.pullback (sectionAlong η[A] T').left) u)
    have hr : (Scheme.Modules.pullback (sectionAlong η[A] T').left).map e.hom ≫
        M'.toRigidified.rigidification.hom = M.toRigidified.rigidification.hom := by
      rw [← cancel_epi ((Scheme.Modules.pullback (sectionAlong η[A] T').left).map u),
        ← Category.assoc, ← Functor.map_comp, hue, hM, hM']
    have h := congrArg ((pullbackPushforwardAdjunction (sectionAlong η[A] T').left).homEquiv _ _) hr
    rw [Adjunction.homEquiv_naturality_left] at h
    exact ((congrArg (e.hom ≫ ·) (homEquiv_toRigidified M')).symm.trans h).trans
      (homEquiv_toRigidified M)

include F in
/-- A pullback along a composite is a pullback of the pullback. -/
theorem Hom.nonempty_hom_of_comp [IsCommMonObj A] {g : T' ⟶ T} {g' : T'' ⟶ T'}
    {L : ConnectionLineBundle A T} {M : ConnectionLineBundle A T'}
    {N : ConnectionLineBundle A T''} (f : Hom g L M) (f' : Hom (g' ≫ g) L N) :
    Nonempty (Hom g' M N) := by
  obtain ⟨N', ⟨h⟩⟩ := exists_hom F g' M
  obtain ⟨c⟩ := nonempty_hom_comp f h
  obtain ⟨d⟩ := Hom.nonempty_hom_id F c f'
  simpa using nonempty_hom_comp h d

end ConnectionLineBundle

end ClassicalLanglands

end
