import Canon.Lemmas.ComplementaryLemmas.CoherentSpectrum.Strict
import Canon.Lemmas.FoundationalLemmas.LinearIsometries.Pullback
import Canon.Lemmas.FoundationalLemmas.SAlgebra.ActionLaws
import Canon.Lemmas.FoundationalLemmas.SAlgebra.SphereSAlgebra

/-!
# Spectra with an action of the isometries as coherent families over trivial groups

An `𝕃`-spectrum `M` over `U` is acted on by all linear isometries `U → U`. So for the trivial group
it has maps `M_V ∧ S^{W-fV} → M_W` along every isometry `f`, which are compatible with composition
and vary continuously along paths of isometries.

## Main definitions

* `ComplementaryLemmas.CoherentSphere.trivialG`: a spectrum as a spectrum with action of the trivial group.
* `ComplementaryLemmas.CoherentSphere.zeta`: the map along an isometry.
* `ComplementaryLemmas.CoherentSphere.path`: the homotopy of such maps along a path of isometries.
* `ComplementaryLemmas.CoherentSphere.coherent`: the coherent family.
-/

universe u v

open CategoryTheory CoordinateFree OnePoint Topology
open CoordinateFree.IndexingSet (mapIsometry)
open FoundationalLemmas.SphereLSpectrum (allLevels)
open FoundationalLemmas FoundationalLemmas.SAlgebra

noncomputable section

namespace ComplementaryLemmas

/-- A map with a continuous inverse induces bijections of homotopy groups. -/
theorem bijective_genLoop_map_of_inverse {S T : Type*} [TopologicalSpace S] [TopologicalSpace T]
    (f : C(S, T)) (g : C(T, S)) (hgf : ∀ x, g (f x) = x) (hfg : ∀ y, f (g y) = y) (n : ℕ) (x : S) :
    Function.Bijective <| Quotient.map' (s₁ := GenLoop.Homotopic.setoid (Fin n) x)
      (s₂ := GenLoop.Homotopic.setoid (Fin n) (f x))
      (fun p => ⟨f.comp p.1, fun t ht => congrArg f (p.2 t ht)⟩)
      (fun _ _ ⟨F⟩ => ⟨F.compContinuousMap _⟩) := by
  refine ⟨fun a b hab => ?_, fun b => ?_⟩
  · induction a using Quotient.inductionOn' with | h p
    induction b using Quotient.inductionOn' with | h q
    obtain ⟨F⟩ := Quotient.eq''.1 hab
    have hg : ∀ r : GenLoop (Fin n) S x, g.comp (f.comp r.1) = r.1 := fun r =>
      ContinuousMap.ext fun t => hgf (r.1 t)
    exact Quotient.sound' ⟨(F.compContinuousMap g).cast (hg p) (hg q)⟩
  · induction b using Quotient.inductionOn' with | h p
    refine ⟨Quotient.mk'' ⟨g.comp p.1, fun t ht => (congrArg g (p.2 t ht)).trans (hgf x)⟩, ?_⟩
    exact congrArg Quotient.mk'' (Subtype.ext (ContinuousMap.ext fun t => hfg (p.1 t)))

namespace CoherentSphere

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- An invariant level as a level. -/
abbrev lev {𝒰 : GUniverse Unit U} (V : 𝒰.indexingSet) : allLevels U := ⟨V.1, V.2.1⟩

variable (𝒰 : GUniverse Unit U)

/-- The trivial group acts trivially on its universes. -/
theorem act_eq (g : Unit) (u : U) : 𝒰.act g u = u := by
  rw [show g = 1 from rfl, map_one]
  rfl

/-- A spectrum with the action of the trivial group. -/
def trivialG (E : Spectrum.{u, v} (allLevels U)) : GSpectrum.{0, u, v} 𝒰 where
  obj :=
    { space V := E.obj.space (lev V)
      base V := E.obj.base (lev V)
      structureMap V W h := E.obj.structureMap (lev V) (lev W) h
      structureMap_base V W h a := E.obj.structureMap_base (lev V) (lev W) h a
      structureMap_infty V W h x := E.obj.structureMap_infty (lev V) (lev W) h x
      structureMap_self V x := E.obj.structureMap_self (lev V) x
      structureMap_trans V W Z h h' x a b :=
        E.obj.structureMap_trans (lev V) (lev W) (lev Z) h h' x a b
      act _ _ x := x
      continuous_act _ := continuous_snd
      act_one _ _ := rfl
      act_mul _ _ _ _ := rfl
      act_base _ _ := rfl
      structureMap_act V W h g x a _ hab :=
        congrArg (fun c => E.obj.structureMap (lev V) (lev W) h (x, .some c))
          (Subtype.ext (hab.trans (act_eq 𝒰 g a))) }
  property V W h := E.property (lev V) (lev W) h

variable {𝕃 : LinearIsometriesMonad.{u, v} U} (M : LSpectrum 𝕃) (𝒰₁ 𝒰₂ : GUniverse Unit U)

/-- The map `M_V ∧ S^{W-fV} → M_W`, `(x, a) ↦ f x + a`, of an isometry `f`. -/
def move (f : LinearIsometrySpace U U) (V W : allLevels U)
    (h : V.1.map f.toLinearIsometry.toLinearMap ≤ W.1) :
    C(M.A.obj.space V × OnePoint ↥(W.1 ⊓ (V.1.map f.toLinearIsometry.toLinearMap)ᗮ),
      M.A.obj.space W) :=
  (M.A.obj.structureMap (mapIsometry f.toLinearIsometry V) W h).comp
    ((LSpectrum.act M f V).prodMap (.id _))

theorem move_apply (f : LinearIsometrySpace U U) (V W : allLevels U) (h)
    (x : M.A.obj.space V) (a) : move M f V W h (x, a) =
      M.A.obj.structureMap (mapIsometry f.toLinearIsometry V) W h (LSpectrum.act M f V x, a) :=
  rfl

theorem move_base (f : LinearIsometrySpace U U) (V W : allLevels U) (h) (a) :
    move M f V W h (M.A.obj.base V, a) = M.A.obj.base W :=
  (congrArg (fun y => M.A.obj.structureMap (mapIsometry f.toLinearIsometry V) W h (y, a))
    (act_base M f V)).trans
      (M.A.obj.structureMap_base (mapIsometry f.toLinearIsometry V) W h a)

theorem move_right (f : LinearIsometrySpace U U) (V W W' : allLevels U) (h) (hW : W.1 ≤ W'.1)
    (x : M.A.obj.space V) (a : ↥(W.1 ⊓ (V.1.map f.toLinearIsometry.toLinearMap)ᗮ))
    (b : ↥(W'.1 ⊓ W.1ᗮ)) (c : ↥(W'.1 ⊓ (V.1.map f.toLinearIsometry.toLinearMap)ᗮ))
    (hc : (c : U) = a + b) :
    M.A.obj.structureMap W W' hW (move M f V W h (x, .some a), .some b) =
      move M f V W' (h.trans hW) (x, .some c) := by
  obtain ⟨c, hc'⟩ := c
  subst hc
  exact M.A.obj.structureMap_trans (mapIsometry f.toLinearIsometry V) W W' h hW
    (LSpectrum.act M f V x) a b

theorem move_left (f : LinearIsometrySpace U U) (V V' W : allLevels U) (hV : V.1 ≤ V'.1) (h')
    (x : M.A.obj.space V) (c : ↥(V'.1 ⊓ V.1ᗮ))
    (a : ↥(W.1 ⊓ (V'.1.map f.toLinearIsometry.toLinearMap)ᗮ))
    (b : ↥(W.1 ⊓ (V.1.map f.toLinearIsometry.toLinearMap)ᗮ)) (hb : (b : U) = f c + a) :
    move M f V' W h' (M.A.obj.structureMap V V' hV (x, .some c), .some a) =
      move M f V W ((Submodule.map_mono hV).trans h') (x, .some b) := by
  obtain ⟨b, hb'⟩ := b
  subst hb
  have hc : f.toLinearIsometry (c : U) ∈ (mapIsometry f.toLinearIsometry V').1 ⊓
      (mapIsometry f.toLinearIsometry V).1ᗮ := by
    refine ⟨Submodule.mem_map_of_mem c.2.1, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact (f.toLinearIsometry.inner_map_map y c.1).trans (c.2.2 y hy)
  rw [move_apply, act_structureMap_apply M f hV x c ⟨_, hc⟩ rfl]
  exact M.A.obj.structureMap_trans _ _ W (Submodule.map_mono hV) h' _ ⟨_, hc⟩ a

/-- Moving along equal isometries. -/
theorem move_congr {f f' : LinearIsometrySpace U U} (hf : f = f') (V W : allLevels U) (h h')
    (x : M.A.obj.space V) (a : ↥(W.1 ⊓ (V.1.map f.toLinearIsometry.toLinearMap)ᗮ))
    (b : ↥(W.1 ⊓ (V.1.map f'.toLinearIsometry.toLinearMap)ᗮ)) (hab : (a : U) = b) :
    move M f V W h (x, .some a) = move M f' V W h' (x, .some b) := by
  subst hf
  exact congrArg (fun c => move M f V W h (x, .some c)) (Subtype.ext hab)

/-- Moving along the identity is the structure map. -/
theorem move_id {f : LinearIsometrySpace U U} (hf : f.toLinearIsometry = LinearIsometry.id)
    (V W : allLevels U) (h) (h' : V.1 ≤ W.1) (x : M.A.obj.space V)
    (a : ↥(W.1 ⊓ (V.1.map f.toLinearIsometry.toLinearMap)ᗮ)) (b : ↥(W.1 ⊓ V.1ᗮ))
    (hab : (a : U) = b) :
    move M f V W h (x, .some a) = M.A.obj.structureMap V W h' (x, .some b) := by
  obtain ⟨f⟩ := f
  subst hf
  exact eq_of_heq (FoundationalLemmas.LinearIsometries.structureMap_heq M.A.obj
    (Subtype.ext (Submodule.map_id V.1)) rfl h h' (act_id M V x) hab)

/-- Moving along two isometries in turn is moving along their composite. -/
theorem move_comp {g f k : LinearIsometrySpace U U}
    (hk : k.toLinearIsometry = g.toLinearIsometry.comp f.toLinearIsometry) (V W W' : allLevels U)
    (h h' h'') (x : M.A.obj.space V) (a : ↥(W.1 ⊓ (V.1.map f.toLinearIsometry.toLinearMap)ᗮ))
    (b : ↥(W'.1 ⊓ (W.1.map g.toLinearIsometry.toLinearMap)ᗮ))
    (c : ↥(W'.1 ⊓ (V.1.map k.toLinearIsometry.toLinearMap)ᗮ)) (hc : (c : U) = g a + b) :
    move M k V W' h'' (x, .some c) =
      move M g W W' h' (move M f V W h (x, .some a), .some b) := by
  obtain ⟨k⟩ := k
  subst hk
  have hV : mapIsometry g.toLinearIsometry (mapIsometry f.toLinearIsometry V) =
      mapIsometry (g.toLinearIsometry.comp f.toLinearIsometry) V :=
    Subtype.ext (Submodule.map_comp _ _ V.1).symm
  let V₁ : allLevels U := mapIsometry f.toLinearIsometry V
  have hd : g.toLinearIsometry (a : U) + (b : U) ∈
      W'.1 ⊓ (mapIsometry g.toLinearIsometry V₁).1ᗮ := by
    rw [hV, ← hc]
    exact c.2
  refine Eq.symm ((move_left M g V₁ W W' h h' (LSpectrum.act M f V x) a b ⟨_, hd⟩ rfl).trans ?_)
  exact eq_of_heq (FoundationalLemmas.LinearIsometries.structureMap_heq M.A.obj hV rfl
    ((Submodule.map_mono h).trans h') h'' (act_act M g f V x) hc.symm)

/-- Moving along an isometry and back is the identity. -/
theorem move_inverse {f g : LinearIsometrySpace U U}
    (hgf : LinearIsometry.id = g.toLinearIsometry.comp f.toLinearIsometry) (V W : allLevels U)
    (h h') (x : M.A.obj.space V) :
    move M g W V h' (move M f V W h (x, .some 0), .some 0) = x := by
  have hV : V.1.map (LinearIsometry.id : U →ₗᵢ[ℝ] U).toLinearMap ≤ V.1 := (Submodule.map_id V.1).le
  exact (move_comp M (k := ⟨LinearIsometry.id⟩) hgf V W V h h' hV x 0 0 0 (by simp)).symm.trans
    ((move_id M (f := ⟨LinearIsometry.id⟩) rfl V V hV le_rfl x 0 0 rfl).trans
      (M.A.obj.structureMap_self V x))

/-- On the sphere spectrum a vector `v` moves to `f v + a`. -/
theorem move_unit (𝕃 : LinearIsometriesMonad.{u, u} U)
    (E : SuspensionSpectrum.{u, 0, u} (allLevels U) (∞ : OnePoint (EuclideanSpace ℝ (Fin 0))))
    (f : LinearIsometrySpace U U) (V W : allLevels U) (h) (v : V.1)
    (a : ↥(W.1 ⊓ (V.1.map f.toLinearIsometry.toLinearMap)ᗮ)) (w : W.1) (hw : (w : U) = f v + a) :
    move (sphereCarrier 𝕃 E) f V W h (E.unit.map V (.some v, .some 0), .some a) =
      E.unit.map W (.some w, .some 0) := by
  obtain ⟨w, hw'⟩ := w
  subst hw
  exact (congrArg (fun y => E.spectrum.obj.structureMap (mapIsometry f.toLinearIsometry V) W h
    (y, .some a)) (act_carrierUnit 𝕃 E f V v)).trans
      (E.unit.map_structureMap (mapIsometry f.toLinearIsometry V) W h
        ⟨f.toLinearIsometry v, Submodule.mem_map_of_mem v.2⟩ a _).symm

/-- The map along an isometry. -/
def zeta (f : LinearIsometrySpace U U) (β₁ β₂ : Unit →* Unit) :
    ChangeOfGroupHom β₁ β₂ f.toLinearIsometry (trivialG 𝒰₁ M.A).obj (trivialG 𝒰₂ M.A).obj where
  map V W h := move M f (lev V) (lev W) h
  map_base V W h a := move_base M f (lev V) (lev W) h a
  map_infty _ W h _ := M.A.obj.structureMap_infty _ (lev W) h _
  map_right V W W' h hW x a b c hc := move_right M f (lev V) (lev W) (lev W') h hW x a b c hc
  map_left V V' W hV h' x c a b hb := move_left M f (lev V) (lev V') (lev W) hV h' x c a b hb
  map_act g V W hW x a _ hb :=
    congrArg (fun c => move M f (lev V) (lev W) hW (x, .some c))
      (Subtype.ext (hb.trans (act_eq 𝒰₂ (β₂ g) a)))

/-- The values of the map along an isometry. -/
theorem zeta_map (f : LinearIsometrySpace U U) (β₁ β₂ : Unit →* Unit) (V : 𝒰₁.indexingSet)
    (W : 𝒰₂.indexingSet) (h) (x : M.A.obj.space (lev V)) (a) :
    (zeta M 𝒰₁ 𝒰₂ f β₁ β₂).map V W h (x, a) =
      move M f (lev V) (lev W) h (x, a) :=
  rfl

/-- The maps along a path of isometries form a homotopy. -/
def path (γ : C(unitInterval, LinearIsometrySpace U U)) (β₁ β₂ : Unit →* Unit) :
    ChangeOfGroupPath β₁ β₂ γ (trivialG 𝒰₁ M.A).obj (trivialG 𝒰₂ M.A).obj where
  hom t := zeta M 𝒰₁ 𝒰₂ (γ t) β₁ β₂
  continuous_thom K hK V W hW := by
    have : T2Space (LinearIsometrySpace U U) :=
      FoundationalLemmas.LinearIsometries.t2Space_linearIsometrySpace
    have : FiniteDimensional ℝ W.1 := W.2.1
    have : FiniteDimensional ℝ V.1 := V.2.1
    have hP : IsClosed {p : unitInterval × W.1 | p.1 ∈ K ∧ (p.2 : U) ∈
        (V.1.map (γ p.1).toLinearIsometry.toLinearMap)ᗮ} := by
      have heq : {p : unitInterval × W.1 | p.1 ∈ K ∧ (p.2 : U) ∈
          (V.1.map (γ p.1).toLinearIsometry.toLinearMap)ᗮ} = (Prod.fst ⁻¹' K) ∩
            ⋂ v : V.1, {p : unitInterval × W.1 |
              inner ℝ ((γ p.1).toLinearIsometry (v : U)) (p.2 : U) = 0} := by
        ext p
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter,
          Submodule.mem_orthogonal]
        refine and_congr_right fun _ => ⟨fun h v => h _ ⟨v, v.2, rfl⟩, ?_⟩
        rintro h _ ⟨v, hv, rfl⟩
        exact h ⟨v, hv⟩
      rw [heq]
      refine (hK.isClosed.preimage continuous_fst).inter (isClosed_iInter fun v => isClosed_eq ?_
        continuous_const)
      exact Continuous.inner ((continuous_linearIsometrySpace_apply_norm (U' := U) V.1).comp
        ((γ.continuous.comp continuous_fst).prodMk continuous_const))
          (continuous_subtype_val.comp continuous_snd)
    have h := continuous_onePointMap_of_compact hK hP
      (f := fun p => (⟨(γ p.1.1, p.1.2), ⟨p.1.1, p.2.1, rfl⟩, p.2.2⟩ :
        {p : LinearIsometrySpace U U × W.1 // p.1 ∈ γ '' K ∧
          (p.2 : U) ∈ (mapIsometry p.1.toLinearIsometry (lev V)).1ᗮ}))
      (by fun_prop) (g := fun b => b.1.2) (by fun_prop) fun _ => rfl
    refine ((continuous_thom_act M (γ '' K) (hK.image γ.continuous) (lev V) (lev W)
      (by rintro _ ⟨t, ht, rfl⟩; exact hW t ht)).comp
        ((h.comp continuous_fst).prodMk continuous_snd)).congr fun q => ?_
    obtain ⟨z, x⟩ := q
    induction z using OnePoint.rec with
    | infty => rfl
    | coe z => rfl

/-- The map along an invertible isometry is an equivalence. -/
theorem isEquivalence_zeta {f g : LinearIsometrySpace U U}
    (hgf : LinearIsometry.id = g.toLinearIsometry.comp f.toLinearIsometry)
    (hfg : LinearIsometry.id = f.toLinearIsometry.comp g.toLinearIsometry) (β₁ β₂ : Unit →* Unit) :
    (zeta M 𝒰₁ 𝒰₂ f β₁ β₂).IsEquivalence := by
  intro K _ V W hW n x
  have hV : W.1.map g.toLinearIsometry.toLinearMap ≤ V.1 := by
    rw [← hW, ← Submodule.map_comp]
    exact ((congrArg (fun k : U →ₗᵢ[ℝ] U => V.1.map k.toLinearMap) hgf.symm).trans
      (Submodule.map_id V.1)).le
  refine bijective_genLoop_map_of_inverse _
    ⟨fun y => ⟨move M g (lev W) (lev V) hV (y.1, .some 0), fun _ _ => rfl⟩, ?_⟩ ?_ ?_ n x
  · exact ((move M g (lev W) (lev V) hV).continuous.comp
      (continuous_subtype_val.prodMk continuous_const)).subtype_mk _
  · exact fun y => Subtype.ext (move_inverse M hgf (lev V) (lev W) hW.le hV y.1)
  · exact fun y => Subtype.ext (move_inverse M hfg (lev W) (lev V) hV hW.le y.1)

/-- An `𝕃`-spectrum as a coherent family over copies of the trivial group, along isometric
isomorphisms. -/
def coherent {ι : Type*} (𝔘 : CoherentUniverses (fun _ : ι => Unit) fun _ => U)
    (𝔦 : InclusionClass fun _ : ι => Unit)
    (h𝔘 : ∀ i k, ∀ α ∈ 𝔘.hom i k, Function.Surjective (𝔘.iso i k α)) : CoherentSpectrum 𝔘 𝔦 where
  spectrum i := trivialG (𝔘.gUniverse i) M.A
  zeta i k α _ := zeta M (𝔘.gUniverse k) (𝔘.gUniverse i) ⟨𝔘.iso i k α⟩ α (MonoidHom.id _)
  zeta_id i V W h h' x a b hab := move_id M (f := ⟨_⟩) (𝔘.iso_id i) (lev V) (lev W) h h' x a b hab
  zeta_comp i k l α δ hα hδ := by
    obtain ⟨p, hp⟩ := 𝔘.iso_comp_joined i k l α δ hα hδ
    exact ⟨p.toContinuousMap, path M _ _ p.toContinuousMap _ _, p.source, p.target, hp,
      fun V W h h' x a b hab => move_congr M p.source (lev V) (lev W) h h' x a b hab,
      fun V W W' h h' h'' x a b c hc => move_comp M
        (congrArg LinearIsometrySpace.toLinearIsometry p.target) (lev V) (lev W) (lev W') h h' h''
          x a b c hc⟩
  isEquivalence i k α hα _ := by
    let e := LinearIsometryEquiv.ofSurjective (𝔘.iso i k α) (h𝔘 i k α hα)
    exact isEquivalence_zeta M _ _ (f := ⟨𝔘.iso i k α⟩) (g := ⟨e.symm.toLinearIsometry⟩)
      (LinearIsometry.ext fun u => (e.symm_apply_apply u).symm)
      (LinearIsometry.ext fun u => (e.apply_symm_apply u).symm) _ _

end CoherentSphere

end ComplementaryLemmas
