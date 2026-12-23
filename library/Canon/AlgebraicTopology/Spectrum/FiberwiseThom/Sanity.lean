import Canon.AlgebraicTopology.Spectrum.FiberwiseThom
import Canon.AlgebraicTopology.ThomSpace.Basic
import Mathlib.Topology.FiberBundle.Constructions
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Canon.AlgebraicTopology.Spectrum.HomotopyCategory

open Bundle Set Filter Topology Metric
open scoped OnePoint

namespace Bundle

section Trivial

variable {B F : Type*} [TopologicalSpace B] [TopologicalSpace F]

/-- The evident map `(X × F)^∞ → X × OnePoint F`, `(x, v) ↦ (x, v)`, `∞_x ↦ (x, ∞)`. -/
def trivialToProd : FiberwiseOnePoint F (Trivial B F) → B × OnePoint F :=
  Sum.elim (fun x => (x.proj, (x.2 : OnePoint F))) fun b => (b, ∞)

/-- The inverse map `X × OnePoint F → (X × F)^∞`. -/
def trivialOfProd (q : B × OnePoint F) : FiberwiseOnePoint F (Trivial B F) :=
  OnePoint.elim q.2 (FiberwiseOnePoint.infty F _ q.1)
    fun v => FiberwiseOnePoint.ofTotalSpace F _ ⟨q.1, v⟩

/-- The fibrewise one-point compactification of the trivial bundle `X × F` (`F` Hausdorff) is
`X × OnePoint F`, by the evident map.
Catalogue: qt-def-fiberwise-one-point-compactification. -/
theorem FiberwiseOnePoint.isHomeomorph_trivialToProd [T2Space F] :
    IsHomeomorph (trivialToProd (B := B) (F := F)) := by
  have hco : ∀ (b : B) (x : TotalSpace F (Trivial B F)),
      (trivializationAt F (Trivial B F) b x).2 = x.2 := fun _ _ => rfl
  have hsnd : Continuous fun x : TotalSpace F (Trivial B F) => x.2 :=
    continuous_snd.comp (Trivial.isInducing_toProd B F).continuous
  have hproj : Continuous fun x : TotalSpace F (Trivial B F) => x.proj :=
    FiberBundle.continuous_proj F (Trivial B F)
  have hmk : Continuous fun q : B × F => (⟨q.1, q.2⟩ : TotalSpace F (Trivial B F)) :=
    (Trivial.homeomorphProd B F).symm.continuous
  have h₁ : Continuous (trivialToProd (B := B) (F := F)) := by
    refine continuous_def.2 fun O hO => (FiberwiseOnePoint.isOpen_iff F _ _).2 ⟨?_, ?_, ?_⟩
    · exact hO.preimage (hproj.prodMk (OnePoint.continuous_coe.comp hsnd))
    · exact hO.preimage (continuous_id.prodMk (continuous_const (y := (∞ : OnePoint F))))
    · intro b hb
      have hb' : ((b, ∞) : B × OnePoint F) ∈ O := hb
      obtain ⟨W, hW, N, hN, hWN⟩ := mem_nhds_prod_iff.1 (hO.mem_nhds hb')
      obtain ⟨K, ⟨-, hK⟩, hKN⟩ := OnePoint.hasBasis_nhds_infty.mem_iff.1 hN
      refine ⟨W, hW, K, hK, fun x hx hxW => ?_⟩
      rw [hco]
      by_contra hxK
      exact hx (hWN (show ((x.proj, (x.2 : OnePoint F)) : B × OnePoint F) ∈ W ×ˢ N from
        ⟨hxW, hKN (Or.inl ⟨x.2, hxK, rfl⟩)⟩))
  have h₂ : Continuous (trivialOfProd (B := B) (F := F)) := by
    refine continuous_def.2 fun V hV => ?_
    obtain ⟨hV₁, hV₂, hV₃⟩ := (FiberwiseOnePoint.isOpen_iff F _ V).1 hV
    refine isOpen_iff_mem_nhds.2 ?_
    rintro ⟨b, _ | v⟩ hq
    · obtain ⟨W, hW, K, hK, hC⟩ := hV₃ b hq
      refine mem_nhds_prod_iff.2 ⟨W ∩ FiberwiseOnePoint.infty F _ ⁻¹' V,
        inter_mem hW (hV₂.mem_nhds hq), (OnePoint.some '' Kᶜ ∪ {∞} : Set (OnePoint F)),
        OnePoint.hasBasis_nhds_infty.mem_of_mem ⟨hK.isClosed, hK⟩, ?_⟩
      rintro ⟨b', _ | w⟩ ⟨⟨hb'W, hb'V⟩, hw⟩
      · exact hb'V
      · by_contra hx
        have hwK : w ∈ K := hC ⟨b', w⟩ hx hb'W
        rcases hw with ⟨w', hw'K, hw'⟩ | hw
        · exact hw'K (Option.some.inj hw' ▸ hwK)
        · exact OnePoint.coe_ne_infty w hw
    · have hS : IsOpen {q : B × F | FiberwiseOnePoint.ofTotalSpace F _ ⟨q.1, q.2⟩ ∈ V} :=
        hV₁.preimage hmk
      have himg := (IsOpenMap.id.prodMap OnePoint.isOpenEmbedding_coe.isOpenMap) _ hS
      refine mem_of_superset (himg.mem_nhds ⟨(b, v), hq, rfl⟩) ?_
      rintro _ ⟨q, hq', rfl⟩
      exact hq'
  exact (Homeomorph.mk
    { toFun := trivialToProd, invFun := trivialOfProd
      left_inv := by rintro (x | b) <;> rfl
      right_inv := by rintro ⟨b, _ | v⟩ <;> rfl } h₁ h₂).isHomeomorph

/-- For the trivial bundle `ℝⁿ` over a point, `E^∞` is the sphere `Sⁿ`.
Catalogue: qt-def-fiberwise-one-point-compactification. -/
theorem FiberwiseOnePoint.nonempty_homeomorph_sphere (n : ℕ) :
    Nonempty (FiberwiseOnePoint (EuclideanSpace ℝ (Fin n)) (Trivial Unit (EuclideanSpace ℝ (Fin n)))
      ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  ⟨(FiberwiseOnePoint.isHomeomorph_trivialToProd.homeomorph _).trans
    ((Homeomorph.punitProd _).trans (onePointEquivSphereOfFinrankEq (by simp)))⟩

end Trivial

variable {B : Type*} (F : Type*) (E : B → Type*)

section Topology

variable [TopologicalSpace B] [TopologicalSpace F] [TopologicalSpace (TotalSpace F E)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle F E]

/-- The section at infinity `X → E^∞`, `x ↦ ∞_x`, is a closed embedding: the points at infinity
carry the topology of `X` and `E` is open in `E^∞`.
Catalogue: qt-def-fiberwise-one-point-compactification. -/
theorem FiberwiseOnePoint.isClosedEmbedding_infty :
    IsClosedEmbedding (FiberwiseOnePoint.infty F E) := by
  refine .of_continuous_injective_isClosedMap ?_ Sum.inr_injective ?_
  · exact continuous_def.2 fun V hV => ((FiberwiseOnePoint.isOpen_iff F E V).1 hV).2.1
  · intro C hC
    refine isOpen_compl_iff.1 ((FiberwiseOnePoint.isOpen_iff F E _).2 ⟨?_, ?_, ?_⟩)
    · rw [show FiberwiseOnePoint.ofTotalSpace F E ⁻¹' (FiberwiseOnePoint.infty F E '' C)ᶜ = univ
        from eq_univ_of_forall fun x => by rintro ⟨c, -, hc⟩; exact Sum.inr_ne_inl hc]
      exact isOpen_univ
    · rw [show FiberwiseOnePoint.infty F E ⁻¹' (FiberwiseOnePoint.infty F E '' C)ᶜ = Cᶜ
        from ext fun b => ⟨fun h hb => h ⟨b, hb, rfl⟩,
          by rintro h ⟨c, hc, hcb⟩; exact h (Sum.inr_injective hcb ▸ hc)⟩]
      exact hC.isOpen_compl
    · intro b _
      refine ⟨univ, univ_mem, ∅, isCompact_empty, fun x hx _ => (hx ?_).elim⟩
      rintro ⟨c, -, hc⟩
      exact Sum.inr_ne_inl hc

/-- The projection `E^∞ → X` is continuous, so `E^∞` is a space over `X`.
Catalogue: qt-def-fiberwise-one-point-compactification. -/
theorem FiberwiseOnePoint.continuous_proj : Continuous (FiberwiseOnePoint.proj F E) :=
  continuous_def.2 fun U hU => (FiberwiseOnePoint.isOpen_iff F E _).2
    ⟨hU.preimage (FiberBundle.continuous_proj F E), hU,
      fun _ hb => ⟨U, hU.mem_nhds hb, ∅, isCompact_empty, fun _ hx hxU => (hx hxU).elim⟩⟩

/-- The fibrewise Thom space along `X → pt` is the Thom space `Tξ` (also for
`X = ∅`, where both are a point).
Catalogue: qt-def-fiberwise-thom-space. -/
theorem FiberwiseThomSpace.nonempty_homeomorph_thomSpace :
    Nonempty (FiberwiseThomSpace F E (fun _ : B => ()) ≃ₜ ThomSpace F E) := by
  let g₁ : FiberwiseOnePoint F E → ThomSpace F E := Sum.elim some fun _ => none
  let g : FiberwiseOnePoint F E ⊕ Unit → ThomSpace F E := Sum.elim g₁ fun _ => none
  have hg : ∀ a, g a = Sum.elim some (fun _ => none)
      (FiberwiseThomSpace.collapse F E (fun _ : B => ()) a) := by
    rintro ((x | b) | u) <;> rfl
  have hs : ∀ a b, FiberwiseThomSpace.collapse F E (fun _ : B => ()) a =
      FiberwiseThomSpace.collapse F E (fun _ : B => ()) b → g a = g b := fun a b h => by
    rw [hg, hg, h]
  have hg₁ : Continuous g₁ := by
    refine continuous_def.2 fun U hU => (FiberwiseOnePoint.isOpen_iff F E _).2 ⟨?_, ?_, ?_⟩
    · exact ((ThomSpace.isOpen_iff F E U).1 hU).1
    · exact isOpen_const (p := (none : ThomSpace F E) ∈ U)
    · intro b hb
      exact ((ThomSpace.isOpen_iff F E U).1 hU).2 hb b
  let inv : ThomSpace F E → FiberwiseThomSpace F E (fun _ : B => ()) := fun o =>
    Option.elim o (FiberwiseThomSpace.mk F E _ (Sum.inr ()))
      fun e => FiberwiseThomSpace.mk F E _ (Sum.inl (FiberwiseOnePoint.ofTotalSpace F E e))
  have hinf : ∀ b : B, FiberwiseThomSpace.mk F E (fun _ : B => ())
      (Sum.inl (FiberwiseOnePoint.infty F E b)) = FiberwiseThomSpace.mk F E _ (Sum.inr ()) :=
    fun _ => Quotient.sound rfl
  have hinv : Continuous inv := by
    refine continuous_def.2 fun O hO => (ThomSpace.isOpen_iff F E _).2 ⟨?_, ?_⟩
    · have hV : IsOpen (FiberwiseThomSpace.mk F E (fun _ : B => ()) ⁻¹' O) :=
        continuous_quotient_mk'.isOpen_preimage O hO
      exact ((FiberwiseOnePoint.isOpen_iff F E _).1 (isOpen_sum_iff.1 hV).1).1
    · intro hn b
      have hV : IsOpen (FiberwiseThomSpace.mk F E (fun _ : B => ()) ⁻¹' O) :=
        continuous_quotient_mk'.isOpen_preimage O hO
      refine ((FiberwiseOnePoint.isOpen_iff F E _).1 (isOpen_sum_iff.1 hV).1).2.2 b ?_
      show FiberwiseThomSpace.mk F E _ (Sum.inl (FiberwiseOnePoint.infty F E b)) ∈ O
      rw [hinf]
      exact hn
  exact ⟨
    { toFun := Quotient.lift (s := Setoid.ker (FiberwiseThomSpace.collapse F E _)) g hs
      invFun := inv
      left_inv := by
        rintro ⟨(x | b) | u⟩
        · rfl
        · exact (hinf b).symm
        · rfl
      right_inv := by rintro (_ | e) <;> rfl
      continuous_toFun :=
        Continuous.quotient_lift (s := Setoid.ker (FiberwiseThomSpace.collapse F E _))
          (hg₁.sumElim continuous_const) hs
      continuous_invFun := hinv }⟩

end Topology

variable {M : Type*} (p : B → M)

/-- Two points at infinity `∞_x`, `∞_{x'}` become equal in `Th^{f.w.}_M(E)` exactly when
`p x = p x'`.
Catalogue: qt-def-fiberwise-thom-space. -/
theorem FiberwiseThomSpace.mk_infty_eq_iff (x x' : B) :
    FiberwiseThomSpace.mk F E p (Sum.inl (FiberwiseOnePoint.infty F E x)) =
        FiberwiseThomSpace.mk F E p (Sum.inl (FiberwiseOnePoint.infty F E x')) ↔ p x = p x' :=
  ⟨fun h => Sum.inr.inj (Quotient.exact h : FiberwiseThomSpace.collapse F E p _ =
      FiberwiseThomSpace.collapse F E p _),
    fun h => Quotient.sound (show FiberwiseThomSpace.collapse F E p _ =
      FiberwiseThomSpace.collapse F E p _ from congrArg Sum.inr h)⟩

section Topology

variable [TopologicalSpace B] [TopologicalSpace M] [TopologicalSpace F]
  [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]

/-- Agreement with the source's Definition 3.6: when `p` is a surjective quotient map, the
composite `E^∞ → E^∞ ⊔ M → Th^{f.w.}_M(E)` is a quotient map, so (with `mk_infty_eq_iff` for the
identifications) `Th^{f.w.}_M(E)` is `E^∞ / (∞_x ∼ ∞_{x'} ⇔ p x = p x')`. For a continuous
surjection that is not a quotient map the pushout topology is strictly coarser.
Catalogue: qt-def-fiberwise-thom-space. -/
theorem FiberwiseThomSpace.isQuotientMap_mk_inl (hp : IsQuotientMap p) :
    IsQuotientMap fun z : FiberwiseOnePoint F E => FiberwiseThomSpace.mk F E p (Sum.inl z) := by
  have hinf : ∀ b : B, FiberwiseThomSpace.mk F E p (Sum.inl (FiberwiseOnePoint.infty F E b)) =
      FiberwiseThomSpace.mk F E p (Sum.inr (p b)) := fun _ => Quotient.sound rfl
  refine ⟨.of_isOpen_preimage_iff_isOpen fun U => ⟨fun hU => ?_, fun hU => ?_⟩, ?_⟩
  · refine isQuotientMap_quotient_mk'.isOpen_preimage.1 (isOpen_sum_iff.2 ⟨hU, ?_⟩)
    refine hp.isOpen_preimage.1 ?_
    have h := ((FiberwiseOnePoint.isOpen_iff F E _).1 hU).2.1
    convert h using 1
    ext b
    exact iff_of_eq (congrArg (· ∈ U) (hinf b)).symm
  · exact (continuous_quotient_mk'.comp continuous_inl).isOpen_preimage U hU
  · rintro ⟨z | m⟩
    · exact ⟨z, rfl⟩
    · obtain ⟨b, rfl⟩ := hp.surjective m
      exact ⟨FiberwiseOnePoint.infty F E b, hinf b⟩

end Topology

/-- Over an empty `X` the section at infinity `M → Th^{f.w.}_M(E)` is a bijection: the fibrewise
Thom space of the empty bundle is `M`, not empty.
Catalogue: qt-def-fiberwise-thom-space. -/
theorem FiberwiseThomSpace.bijective_infty_of_isEmpty [IsEmpty B] :
    Function.Bijective (FiberwiseThomSpace.infty F E p) := by
  refine ⟨fun m m' h => Sum.inr.inj (Quotient.exact h : FiberwiseThomSpace.collapse F E p _ =
      FiberwiseThomSpace.collapse F E p _), ?_⟩
  rintro ⟨(x | b) | m⟩
  · exact isEmptyElim x.proj
  · exact isEmptyElim b
  · exact ⟨m, rfl⟩

/-- The bijection `Bool → Prop`, `b ↦ (b = true)`, from the discrete two-point space onto the
Sierpiński space: continuous and onto, not a quotient map. -/
def boolToProp (b : Bool) : Prop := b = true

/-- The pushout is not the printed quotient when `p` is onto and not a quotient map. For the zero
bundle over the discrete two-point space `X = Bool`, along `boolToProp : Bool → Prop` onto the
Sierpiński space, the fibrewise Thom space is not discrete: its point `∞_False` is not open,
because `{False}` is not open in `M`. The printed quotient (Schommer-Pries, Definition 3.6,
p. 25) identifies nothing here, `p` being injective, and is the discrete space `E^∞` (not proved in this library). So the pushout topology is strictly coarser
than that of the printed quotient.
Catalogue: qt-def-fiberwise-thom-space. -/
theorem FiberwiseThomSpace.not_discreteTopology_boolToProp :
    ¬ DiscreteTopology (FiberwiseThomSpace Unit (Trivial Bool Unit) boolToProp) := by
  intro h
  have hc : Continuous (FiberwiseThomSpace.infty Unit (Trivial Bool Unit) boolToProp) :=
    continuous_quot_mk.comp continuous_inr
  have hs : FiberwiseThomSpace.infty Unit (Trivial Bool Unit) boolToProp ⁻¹'
      {FiberwiseThomSpace.infty Unit (Trivial Bool Unit) boolToProp False} = {False} := by
    ext m
    refine ⟨fun hm => ?_, fun hm => ?_⟩
    · have hm' : FiberwiseThomSpace.infty Unit (Trivial Bool Unit) boolToProp m =
          FiberwiseThomSpace.infty Unit (Trivial Bool Unit) boolToProp False := hm
      exact Sum.inr_injective (Quotient.exact hm')
    · rw [Set.mem_singleton_iff.1 hm]
      rfl
  have ho : IsOpen ({False} : Set Prop) := by
    rw [← hs]
    exact (isOpen_discrete _).preimage hc
  have hmem : ({False} : Set Prop) ∈ 𝓝 False := ho.mem_nhds rfl
  rw [nhds_false] at hmem
  have hT : True ∈ ({False} : Set Prop) := Filter.mem_top.1 hmem ▸ Set.mem_univ True
  exact true_ne_false hT

end Bundle

universe u v

namespace CoordinateFree

open CategoryTheory

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {A : IndexingSet U}

/-- Agreement of `Spectrum.MappingCone` with the levelwise cofibre `X ∪ CA` of a map `f : A → X`
of spectra, `CAₙ = Aₙ × [0,1] / (Aₙ × {1} ∪ * × [0,1])`: the levelwise map
`Xₙ ⊔ (Aₙ × [0,1]) → (Cf)ₙ` given by `i` and the cone map makes exactly the reduced-cone
identifications (`Aₙ × {1}` and `* × [0,1]` go to the basepoint) and glues `(a, 0)` to `f a`;
and `Cf` is the pushout `X ∪_A CA`: maps out of `Cf` are determined by their restrictions to `X`
and to `CA`, and every compatible pair (a map `g` on `X` and a map on `CA` restricting to `g ∘ f`
on `A × {0}`) extends.
Catalogue: qt-def-mapping-cone-spectrum. -/
theorem mappingCone_levelwise_agreement {E E' : Spectrum.{u, v} A} {f : E ⟶ E'}
    (C : Spectrum.MappingCone f) :
    (∀ V x, C.cone.map V (0, x) = C.inl.hom.map V (f.hom.map V x)) ∧
    (∀ V x, C.cone.map V (1, x) = C.spectrum.obj.base V) ∧
    (∀ V t, C.cone.map V (t, E.obj.base V) = C.spectrum.obj.base V) ∧
    (∀ (Y : Spectrum.{u, v} A) (φ ψ : C.spectrum ⟶ Y), C.inl ≫ φ = C.inl ≫ ψ →
      (∀ V t x, φ.hom.map V (C.cone.map V (t, x)) = ψ.hom.map V (C.cone.map V (t, x))) →
        φ = ψ) ∧
    (∀ (Y : Spectrum.{u, v} A) (g : E' ⟶ Y)
      (H : Prespectrum.Homotopy (f ≫ g).hom (Prespectrum.constHom E.obj Y.obj)),
      ∃ φ : C.spectrum ⟶ Y, C.inl ≫ φ = g ∧
        ∀ V t x, φ.hom.map V (C.cone.map V (t, x)) = H.map V (t, x)) := by
  refine ⟨fun V x => C.cone.map_zero V x, fun V x => C.cone.map_one V x,
    fun V t => C.cone.map_base V t, fun Y φ ψ hinl hcone => ?_,
    fun Y g H => (C.universal Y g H).exists⟩
  let H : Prespectrum.Homotopy (f ≫ C.inl ≫ φ).hom (Prespectrum.constHom E.obj Y.obj) :=
    { map := fun V => (φ.hom.map V).comp (C.cone.map V)
      map_base := fun V t => by
        show φ.hom.map V (C.cone.map V (t, E.obj.base V)) = Y.obj.base V
        rw [C.cone.map_base]
        exact φ.hom.map_base V
      map_structureMap := fun V W h t p => by
        show φ.hom.map W (C.cone.map W (t, E.obj.structureMap V W h p)) = _
        rw [C.cone.map_structureMap, φ.hom.map_structureMap]
        rfl
      map_zero := fun V x => by
        show φ.hom.map V (C.cone.map V (0, x)) = _
        rw [C.cone.map_zero]
        rfl
      map_one := fun V x => by
        show φ.hom.map V (C.cone.map V (1, x)) = _
        rw [C.cone.map_one]
        exact φ.hom.map_base V }
  exact (C.universal Y (C.inl ≫ φ) H).unique ⟨rfl, fun _ _ _ => rfl⟩
    ⟨hinl.symm, fun V t x => (hcone V t x).symm⟩

end CoordinateFree
