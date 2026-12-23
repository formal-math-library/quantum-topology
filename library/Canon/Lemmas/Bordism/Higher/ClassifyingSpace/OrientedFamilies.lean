/-
The oriented bordisms under bordisms with a tangential structure.
-/
import Canon.Lemmas.Bordism.Higher.ClassifyingSpace.StructureLifts
import Canon.Lemmas.Bordism.Higher.ClassifyingSpace.StrNerve

/-!
# Tangential structures give orientations

A structure for a bundle of rank `n` with a continuous family of orientations of the fibres gives
orientations of the vertical tangent spaces of a family of bordisms.  This is a simplicial map from
the space of bordisms with a structure to the space of oriented bordisms, which are the objects of
the simplicial groupoid of oriented bordisms.

## Main definitions

* `HigherBord.PBordStr.toOriented hω K`: the map to the space of oriented bordisms.

## Main results

* `HigherBord.exists_inclGraph`: an oriented bordism can be embedded in `ℝ^R × ℝ^d` for a large `R`.
-/

open Bundle CategoryTheory Opposite Simplicial Set Topology

noncomputable section

namespace HigherBord

variable {r n d l : ℕ} {k : Fin d → ℕ} {ν Y : Type}

/-- The graph of a family of bordisms with a function of the tuples of vertical vectors, as a chain
of no isomorphisms. -/
def inclGraph {M : Set (Total r d l)} (f : verticalTuples ν M → Y) : Set (ChainPoint ν Y d 0 l) :=
  chainGraph (fun _ x => PointInf.extend r d (x.1, x.2.1)) (fun _ _ => PointInf.extend r d) f

/-- The inclusion into `ℝ^∞ × ℝ^d` is injective. -/
theorem PointInf.extend_injective (r d : ℕ) : Function.Injective (PointInf.extend r d) :=
  fun _ _ h => Prod.ext (extendZero_injective r (congrArg Prod.fst h)) (congrArg Prod.snd h :)

theorem mem_inclGraph_iff {M : Set (Total r d l)} {f : verticalTuples ν M → Y}
    (q : Total r d l × (ν → (Fin r → ℝ) × (Fin d → ℝ))) (y : Y) :
    ((fun _ => (PointInf.extend r d (q.1.1, q.1.2.1), fun a => PointInf.extend r d (q.2 a)),
      q.1.2.2), y) ∈ inclGraph f ↔ ∃ hq, f ⟨q, hq⟩ = y := by
  constructor
  · rintro ⟨q', h⟩
    have h₁ : PointInf.extend r d (q'.1.1.1, q'.1.1.2.1) = PointInf.extend r d (q.1.1, q.1.2.1) :=
      congrArg (fun z => (z.1.1 0).1) h
    have h₂ : ∀ a, PointInf.extend r d (q'.1.2 a) = PointInf.extend r d (q.2 a) := fun a =>
      congrFun (congrArg (fun z => (z.1.1 0).2) h) a
    have h₃ : q'.1.1.2.2 = q.1.2.2 := congrArg (fun z => z.1.2) h
    have h₄ := PointInf.extend_injective r d h₁
    obtain rfl : q'.1 = q := Prod.ext (Prod.ext (congrArg Prod.fst h₄ :)
      (Prod.ext (congrArg Prod.snd h₄ :) h₃)) (funext fun a => PointInf.extend_injective r d (h₂ a))
    exact ⟨q'.2, congrArg Prod.snd h⟩
  · rintro ⟨hq, rfl⟩
    exact ⟨⟨q, hq⟩, rfl⟩

/-- The image of a family of oriented bordisms, embedded in `ℝ^R × ℝ^d` for a large `R`. -/
theorem exists_inclGraph (P : (orientedKind n k).Chain 0 l) (N₀ : ℕ) :
    ∃ (R : ℕ) (σ : PBordSimplex R n d k l) (f : verticalTuples (Fin n) σ.M → SignType), N₀ ≤ R ∧
      (orientedKind n k).Mem σ f ∧ σ.I = P.1.1 ∧ inclGraph f = P.1.2 := by
  obtain ⟨r, σ, f, φ, φ', hf, hφ, hI, hG⟩ := P.2
  obtain ⟨φ, rfl⟩ : ∃ φ₀, φ = fun _ => φ₀ :=
    ⟨φ 0, funext fun i => congrArg φ (Fin.fin_one_eq_zero i)⟩
  obtain ⟨φ', rfl⟩ : ∃ φ₀, φ' = fun _ => φ₀ :=
    ⟨φ' 0, funext fun i => congrArg φ' (Fin.fin_one_eq_zero i)⟩
  have h : IsReembedding σ φ φ' := hφ 0
  obtain ⟨N₁, hN₁⟩ := h.finite
  obtain ⟨N, hN₀, hN₁'⟩ : ∃ N, N₀ ≤ N ∧ N₁ ≤ N := ⟨max N₀ N₁, le_max_left _ _, le_max_right _ _⟩
  have hN : ∀ i, N ≤ i → ∀ x ∈ σ.M, (φ x).1 i = 0 ∧
      ∀ v ∈ verticalSpace σ.M x, (φ' x v).1 i = 0 :=
    fun i hi => hN₁ i (hN₁'.trans hi)
  obtain ⟨R, hR⟩ : ∃ R, R = N + (r + d + 1 - n) := ⟨_, rfl⟩
  let p (q : verticalTuples (Fin n) (h.image hN hR).M) : verticalTuples (Fin n) σ.M :=
    ⟨((h.point hN hR ⟨q.1.1, q.2.1⟩).1, fun i => (h.pullEquiv hN hR ⟨q.1.1, q.2.1⟩
      ⟨q.1.2 i, q.2.2 i⟩).1), (h.point hN hR ⟨q.1.1, q.2.1⟩).2, fun i =>
        (h.pullEquiv hN hR ⟨q.1.1, q.2.1⟩ ⟨q.1.2 i, q.2.2 i⟩).2⟩
  have hp : Continuous p := by
    have hpt : Continuous fun q : verticalTuples (Fin n) (h.image hN hR).M =>
        (⟨q.1.1, q.2.1⟩ : (h.image hN hR).M) :=
      (continuous_fst.comp continuous_subtype_val).subtype_mk _
    refine Continuous.subtype_mk ((continuous_subtype_val.comp
      ((h.continuous_point hN hR).comp hpt)).prodMk (continuous_pi fun i => ?_)) _
    have hi : Continuous fun q : verticalTuples (Fin n) (h.image hN hR).M =>
        (⟨(q.1.1, q.1.2 i), q.2.1, q.2.2 i⟩ : verticalBundle (h.image hN hR).M) :=
      ((continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_apply i).comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _
    exact continuous_snd.comp (continuous_subtype_val.comp ((h.continuous_preimage hN hR).comp hi))
  have hR' : ∀ i, R ≤ i → N ≤ i := fun i hi => by omega
  have key : ∀ q, ((fun _ => (PointInf.extend R d (q.1.1.1, q.1.1.2.1), fun a =>
      PointInf.extend R d (q.1.2 a)), q.1.1.2.2) : (Fin 1 → _) × ExtSimplex l) =
        (fun _ => (φ (p q).1.1, fun a => φ' (p q).1.1 ((p q).1.2 a)), (p q).1.1.2.2) :=
    fun q => by
      have h₀ := h.imageMap_point hN hR ⟨q.1.1, q.2.1⟩
      refine Prod.ext (funext fun _ => Prod.ext ?_ (funext fun a => ?_))
        (congrArg (fun z => z.2.2) h₀.symm :)
      · exact (congrArg (fun z : Total R d l => PointInf.extend R d (z.1, z.2.1)) h₀.symm).trans
          (PointInf.extend_truncate fun i hi => (hN i (hR' i hi) _ (p q).2.1).1)
      · exact (congrArg (PointInf.extend R d) (h.truncate_pullEquiv hN hR ⟨q.1.1, q.2.1⟩
          ⟨q.1.2 a, q.2.2 a⟩).symm).trans (PointInf.extend_truncate fun i hi =>
            (hN i (hR' i hi) _ (p q).2.1).2 _ ((p q).2.2 a))
  refine ⟨R, h.image hN hR, fun q => f (p q), by omega, ⟨fun x => ?_, fun s hs =>
    (hf.2 s hs).preimage hp⟩, hI, ?_⟩
  · exact (hf.1 (h.point hN hR x)).comp (h.pullEquiv hN hR x)
  · rw [← hG]
    refine Set.ext fun z => ⟨?_, ?_⟩
    · rintro ⟨q, rfl⟩
      exact ⟨p q, Prod.ext (key q).symm rfl⟩
    · rintro ⟨q, rfl⟩
      let q' : verticalTuples (Fin n) (h.image hN hR).M :=
        ⟨(imageMap R φ q.1.1, fun a => (φ' q.1.1 (q.1.2 a)).truncate R), ⟨q.1.1, q.2.1, rfl⟩,
          fun a => (h.mem_verticalSpace_image hN hR q.2.1 _).2 ⟨_, q.2.2 a, rfl⟩⟩
      have e₀ : (p q').1.1 = q.1.1 := h.injOn_imageMap (fun i hi y hy => (hN i (hR' i hi) y hy).1)
        (p q').2.1 q.2.1 (h.imageMap_point hN hR ⟨q'.1.1, q'.2.1⟩)
      have hp : p q' = q := Subtype.ext (Prod.ext e₀ (funext fun a => h.injOn_truncate hN hR q.2.1
        (e₀ ▸ (p q').2.2 a) (q.2.2 a) ((congrArg (fun x => (φ' x ((p q').1.2 a)).truncate R)
          e₀.symm).trans (h.truncate_pullEquiv hN hR ⟨q'.1.1, q'.2.1⟩ ⟨q'.1.2 a, q'.2.2 a⟩))))
      exact ⟨q', Prod.ext ((key q').trans (by rw [hp])) (congrArg f hp)⟩

section Map

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  (ω : ∀ x, (Fin n → E x) → SignType)

/-- The signs of the frames of the vertical tangent spaces, from the graph of a tangential
structure. -/
def signGraph (G : Set (GraphInf (EuclideanSpace ℝ (Fin n)) E d l)) :
    Set (ChainPoint (Fin n) SignType d 0 l) :=
  {z | ∃ (x : X) (e : Fin n → E x), ω x e = z.2 ∧
    ((((z.1.1 0).1.1, (z.1.1 0).1.2, z.1.2), 0), ⟨x, 0⟩) ∈ G ∧
      ∀ i, ((((z.1.1 0).1.1, (z.1.1 0).1.2, z.1.2), (z.1.1 0).2 i), ⟨x, e i⟩) ∈ G}

variable [∀ x, TopologicalSpace (E x)] [FiberBundle (EuclideanSpace ℝ (Fin n)) E]
  [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]

theorem signGraph_graphInf (τ : StrSimplex (EuclideanSpace ℝ (Fin n)) E r n d k l) :
    signGraph ω τ.graphInf = inclGraph (τ.sign ω) := by
  refine Set.ext fun z => ⟨?_, ?_⟩
  · rintro ⟨x, e, he, ⟨q₀, h₀⟩, h⟩
    choose q h using h
    have hq : ∀ i, (q i).1.1 = q₀.1.1 := fun i => Total.toInf_injective
      ((congrArg (fun w => w.1.1) (h i)).trans (congrArg (fun w => w.1.1) h₀).symm)
    obtain rfl : τ.base ⟨q₀.1.1, q₀.2.1⟩ = x := congrArg (fun w => w.2.proj) h₀
    have hv : ∀ i, (q i).1.2 ∈ verticalSpace τ.M q₀.1.1 := fun i => hq i ▸ (q i).2.2
    refine ⟨⟨(q₀.1.1, fun i => (q i).1.2), q₀.2.1, hv⟩, Prod.ext (Prod.ext (funext fun j => ?_)
      (congrArg (fun w => w.1.1.2.2) h₀ :)) ?_⟩
    · rw [Fin.fin_one_eq_zero j]
      exact Prod.ext (Prod.ext (congrArg (fun w => w.1.1.1) h₀ :)
        (congrArg (fun w => w.1.1.2.1) h₀ :)) (funext fun i => congrArg (fun w => w.1.2) (h i))
    · refine Eq.trans (congrArg (ω _) (funext fun i =>
        (TotalSpace.mk_inj (F := EuclideanSpace ℝ (Fin n))).1 ?_)) he
      exact (τ.total_congr (q := ⟨(q₀.1.1, (q i).1.2), q₀.2.1, hv i⟩)
        (Prod.ext (hq i).symm rfl)).trans (congrArg Prod.snd (h i))
  · rintro ⟨q, rfl⟩
    refine ⟨τ.base ⟨q.1.1, q.2.1⟩, fun i => τ.triv ⟨q.1.1, q.2.1⟩ ⟨q.1.2 i, q.2.2 i⟩, rfl,
      ⟨⟨(q.1.1, 0), q.2.1, zero_mem _⟩, Prod.ext (Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl))
        (congrArg (TotalSpace.mk _) (map_zero (τ.triv ⟨q.1.1, q.2.1⟩)))⟩,
      fun i => ⟨⟨(q.1.1, q.1.2 i), q.2.1, q.2.2 i⟩, rfl⟩⟩
    simp [extendZero]

variable {ω}

/-- The orientation of a family of bordisms with a tangential structure for an oriented bundle. -/
theorem mem_sign (hω : IsUniversalOrientation ω)
    (τ : StrSimplex (EuclideanSpace ℝ (Fin n)) E r n d k l) :
    (orientedKind n k).Mem τ.toPBordSimplex (τ.sign ω) := by
  refine ⟨fun x => (hω.isOrientationSign _).comp (τ.triv x), fun s hs => isOpen_iff_mem_nhds.2 ?_⟩
  rintro q rfl
  have hc : Continuous fun q : verticalTuples (Fin n) τ.M => (τ.base ⟨q.1.1, q.2.1⟩,
      fun i => τ.total ⟨(q.1.1, q.1.2 i), q.2.1, q.2.2 i⟩) :=
    (τ.continuous_base.comp ((continuous_fst.comp continuous_subtype_val).subtype_mk _)).prodMk
      (continuous_pi fun i => τ.continuous_total.comp (((continuous_fst.comp
        continuous_subtype_val).prodMk ((continuous_apply i).comp (continuous_snd.comp
          continuous_subtype_val))).subtype_mk _))
  filter_upwards [hc.continuousAt.eventually (hω.eventually hs ⟨_, rfl, fun _ => rfl⟩)] with q hq
  exact hq _ ⟨_, rfl, fun _ => rfl⟩

/-- The family of oriented bordisms under a family with a tangential structure. -/
def StableStrSimplex.toOriented (hω : IsUniversalOrientation ω)
    (p : StableStrSimplex (EuclideanSpace ℝ (Fin n)) E n d k l) : (orientedKind n k).Chain 0 l :=
  ⟨(p.1.1, signGraph ω p.1.2), by
    obtain ⟨r, τ, hI, hG⟩ := p.2
    exact ⟨r, τ.toPBordSimplex, τ.sign ω, _, _, mem_sign hω τ, fun _ => isReembedding_extend _, hI,
      (signGraph_graphInf ω τ).symm.trans (congrArg _ hG)⟩⟩

/-- The map from a level of the space of bordisms with a tangential structure to the families of
oriented bordisms. -/
def PBordStr.toOriented (hω : IsUniversalOrientation ω) (K : (Fin d → SimplexCategory)ᵒᵖ) :
    (PBordStr (EuclideanSpace ℝ (Fin n)) E n d).obj K ⟶
      (orientedKind n fun i => (K.unop i).len).nerve.obj (op ⦋0⦌) where
  app _ := TypeCat.ofHom (StableStrSimplex.toOriented hω)
  naturality _ _ _ := rfl

end Map

end HigherBord
