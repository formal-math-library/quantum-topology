import Canon.Bridge.Proofs.FactorizationHomology.Properties.FatSlice
import Canon.Bridge.Proofs.InfinityCat.PointwiseColimit.ArrowsCylinder
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FinalOverBase
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.MappingSimplexColimit

/-!
# Colimits that a pointwise left extension preserves

Let `j : C ⟶ P` and let `F : P ⟶ D` be a pointwise left extension of its restriction along `j` at
the values of a cocone `k` in `P` and at its cone point `X`: the arrows from `j` into each form a
colimit cocone after `F`. If for every object `c` of `C` the arrows from `j c` into the diagram
are weakly equivalent to those into the whole cocone, then `F` carries `k` to a colimit cocone.

The comparison runs through the mapping cylinder of the arrows into the cocone, to which the
cocones extend, and from the arrows into the diagram along a map over `C` which is fibrewise a
weak equivalence.

See more: Lurie, *Higher topos theory*, Lemma 5.5.8.14 and Lemma 5.1.5.5.

## Main results

* `SSet.IsColimitCylinder.precomp_iff_of_extends`
* `SSet.exists_pushTip`
* `SSet.isColimitCylinder_comp_iff_of_pointwise`, `SSet.isColimitCylinder_comp_of_pointwise`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)

universe u

noncomputable section

namespace SSet

variable {C P D K X : SSet.{u}}

/-- A homotopy whose values are constant in time has invertible tracks. -/
private theorem isEquivalenceEdge_of_constant_track [Quasicategory D] {B : SSet.{u}}
    (H : K ⊗ Δ[1] ⟶ B) (g : B ⟶ D) (f : K ⟶ D) (e : H ≫ g = fst _ _ ≫ f) (v : K _⦋0⦌) :
    IsEquivalenceEdge_o (Edge.mk'
      (g.app (op ⦋1⦌) (H.app _ (K.σ 0 v, stdSimplex.objMk₁ 1)))) :=
  isEquivalenceEdge_of_edge_eq (e := Edge.mk' (D.σ 0 (f.app _ v)))
    ((NatTrans.naturality_apply f _ v).symm.trans (ConcreteCategory.congr_hom
      (NatTrans.congr_app e (op ⦋1⦌))
      ((K.σ 0 v, stdSimplex.objMk₁ 1) : (K ⊗ Δ[1]) _⦋1⦌)).symm) (isEquivalenceEdge_σ _)

/-- The map of the fibres over a vertex given by a map over the base. -/
def vertexFibreMap {E S : SSet.{u}} {p : K ⟶ S} {p' : E ⟶ S} (v : E ⟶ K) (hv : v ≫ p = p')
    (s : (Δ[0] : SSet.{u}) ⟶ S) : (vertexFibre p' s : SSet.{u}) ⟶ (vertexFibre p s : SSet.{u}) :=
  Subcomplex.lift ((vertexFibre p' s).ι ≫ v) (by
    rintro m - ⟨⟨z, y, hy⟩, rfl⟩
    exact ⟨y, hy.trans (ConcreteCategory.congr_hom (NatTrans.congr_app hv m) z).symm⟩)

/-- A map over the base is a weak equivalence after base change along the slice under a vertex if
it is one on the fibres and both fibres include by weak equivalences. -/
theorem isWeakEquivalence_baseChange_map_of_vertexFibreMap {E S : SSet.{u}} [Quasicategory S]
    {p : K ⟶ S} {p' : E ⟶ S} (v : E ⟶ K) (hv : v ≫ p = p') (s : (Δ[0] : SSet.{u}) ⟶ S)
    (h : Canon.IsWeakEquivalence (vertexFibreMap v hv s))
    (hp : Canon.IsWeakEquivalence (baseChange.fibreInclusion (coconeSpace_o.apex s)
      (coconeSpace_o.constantCocone_apex s) p))
    (hp' : Canon.IsWeakEquivalence (baseChange.fibreInclusion (coconeSpace_o.apex s)
      (coconeSpace_o.constantCocone_apex s) p')) :
    Canon.IsWeakEquivalence (baseChange.map (coconeSpace_o.apex s) (π := v ≫ p) v rfl) := by
  subst hv
  refine (hp'.comp_iff_right).1 ?_
  have e : baseChange.fibreInclusion (coconeSpace_o.apex s) (coconeSpace_o.constantCocone_apex s)
        (v ≫ p) ≫ baseChange.map (coconeSpace_o.apex s) (π := v ≫ p) v rfl =
      vertexFibreMap v rfl s ≫ baseChange.fibreInclusion (coconeSpace_o.apex s)
        (coconeSpace_o.constantCocone_apex s) p :=
    (cancel_mono (baseChange.complex (coconeSpace_o.apex s) p).ι).1 (SSet.hom_ext fun _ ↦ rfl)
  rw [e]
  exact h.comp hp

variable [Quasicategory X]

/-- Two cocones under a diagram which agree on a part from which cocones extend are colimit
cocones together, after restriction along any map. -/
theorem IsColimitCylinder.precomp_iff_of_extends {B : SSet.{u}} {A : B.Subcomplex} {G : B ⟶ X}
    (hA : ExtendsCocones A G) {z : X _⦋0⦌} {c c' : B ⊗ Δ[1] ⟶ X} (c₀ : ι₀ ≫ c = G)
    (c₁ : ι₁ ≫ c = const z) (c₀' : ι₀ ≫ c' = G) (c₁' : ι₁ ≫ c' = const z)
    (hc : A.ι ▷ Δ[1] ≫ c = A.ι ▷ Δ[1] ≫ c') (f : K ⟶ B) :
    IsColimitCylinder (f ▷ Δ[1] ≫ c) z ↔ IsColimitCylinder (f ▷ Δ[1] ≫ c') z := by
  classical
  let W' : (Δ[1] : SSet.{u}).Subcomplex := ∂Δ[1]
  let v : ∀ {m}, ((A.unionProd W' : SSet.{u}) ⊗ Δ[1]).obj m → X.obj m := fun {m} q ↦
    if ∀ i, stdSimplex.asOrderHom q.1.1.2 i = 0 then c.app m (q.1.1.1, q.2)
    else c'.app m (q.1.1.1, q.2)
  have hv : ∀ {m} (x : B.obj m) (hx : x ∈ A.obj m) (e : (Δ[1] : SSet.{u}).obj m),
      c.app m (x, e) = c'.app m (x, e) := fun {m} x hx e ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app hc m)
      ((⟨x, hx⟩, e) : ((A : SSet.{u}) ⊗ Δ[1]).obj m)
  let k : (A.unionProd W' : SSet.{u}) ⊗ Δ[1] ⟶ X :=
    { app := fun m ↦ ↾v
      naturality := fun m m' θ ↦ ConcreteCategory.hom_ext _ _ fun q ↦ by
        obtain ⟨⟨⟨x, s⟩, hq⟩, e⟩ := q
        show v (((A.unionProd W' : SSet.{u}) ⊗ Δ[1]).map θ (⟨(x, s), hq⟩, e)) =
          X.map θ (v (⟨(x, s), hq⟩, e))
        by_cases h : ∀ i, stdSimplex.asOrderHom s i = 0
        · exact (if_pos fun i ↦ h (θ.unop.toOrderHom i)).trans
            ((NatTrans.naturality_apply c θ ((x, e) : (B ⊗ Δ[1]).obj m)).trans
              (congrArg (X.map θ) (if_pos h).symm))
        · refine Eq.trans ?_ ((NatTrans.naturality_apply c' θ
            ((x, e) : (B ⊗ Δ[1]).obj m)).trans (congrArg (X.map θ) (if_neg h).symm))
          by_cases h' : ∀ i, stdSimplex.asOrderHom ((Δ[1] : SSet.{u}).map θ s) i = 0
          · refine (if_pos h').trans (hv _ (A.map θ ?_) _)
            rcases hq with ⟨-, hs⟩ | ⟨hx, -⟩
            · rcases (mem_boundary_one_iff s).1 hs with hs | hs
              · exact absurd hs h
              · exact absurd ((hs (θ.unop.toOrderHom 0)).symm.trans (h' 0)) (by decide)
            · exact hx
          · exact if_neg h' }
  obtain ⟨H, H₀, H₁, hH⟩ := hA W' (const z) k
    (SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun q ↦ by
      show v (ι₀.app m q) = G.app m q.1.1
      by_cases h : ∀ i, stdSimplex.asOrderHom q.1.2 i = 0
      · exact (if_pos h).trans (ConcreteCategory.congr_hom (NatTrans.congr_app c₀ m) _)
      · exact (if_neg h).trans (ConcreteCategory.congr_hom (NatTrans.congr_app c₀' m) _))
    (SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun q ↦ by
      show v (ι₁.app m q) = (const z : (Δ[1] : SSet.{u}) ⟶ X).app m q.1.2
      by_cases h : ∀ i, stdSimplex.asOrderHom q.1.2 i = 0
      · exact (if_pos h).trans (ConcreteCategory.congr_hom (NatTrans.congr_app c₁ m) q.1.1)
      · exact (if_neg h).trans (ConcreteCategory.congr_hom (NatTrans.congr_app c₁' m) q.1.1))
  have hz : ι₁ ≫ H = const z := H₁.trans (comp_const _ _)
  have he : (ι₀ : B ⟶ B ⊗ Δ[1]) ▷ Δ[1] ≫ H = c ∧ (ι₁ : B ⟶ B ⊗ Δ[1]) ▷ Δ[1] ≫ H = c' := by
    constructor <;> refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨x, e⟩ ↦ ?_
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hH m)
        ((⟨ι₀.app m x, Or.inl ⟨trivial, (mem_boundary_one_iff _).2 (Or.inl fun _ ↦ rfl)⟩⟩, e) :
          ((A.unionProd W' : SSet.{u}) ⊗ Δ[1]).obj m)).trans (if_pos fun _ ↦ rfl)
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hH m)
        ((⟨ι₁.app m x, Or.inl ⟨trivial, (mem_boundary_one_iff _).2 (Or.inr fun _ ↦ rfl)⟩⟩, e) :
          ((A.unionProd W' : SSet.{u}) ⊗ Δ[1]).obj m)).trans
            (if_neg fun h ↦ absurd (h 0) (show ¬ (1 : Fin 2) = 0 by decide))
  have := IsColimitCylinder.precomp_iff_of_homotopy hz (f ▷ Δ[1]) fun x ↦
    isEquivalenceEdge_of_edge_eq (e := Edge.mk' (X.σ 0 (G.app _ (f.app _ x)))) (by
      rw [H₀]
      show X.σ 0 (G.app _ (f.app _ x)) = G.app _ (f.app _ (K.σ 0 x))
      exact ((NatTrans.naturality_apply (f ≫ G) _ x)).symm) (isEquivalenceEdge_σ _)
  rwa [ι₀_comp, ι₁_comp, comp_whiskerRight_assoc, comp_whiskerRight_assoc, he.1, he.2] at this

omit [Quasicategory X] in
/-- A diagram constant on a part from which cocones extend has a cocone constant on that part. -/
theorem ExtendsCocones.exists_cylinder {B : SSet.{u}} {A : B.Subcomplex} {G : B ⟶ X}
    (hA : ExtendsCocones A G) {z : X _⦋0⦌} (hG : A.ι ≫ G = const z) :
    ∃ ξ : B ⊗ Δ[1] ⟶ X, ι₀ ≫ ξ = G ∧ ι₁ ≫ ξ = const z ∧ A.ι ▷ Δ[1] ≫ ξ = const z := by
  obtain ⟨ξ', ξ'₀, ξ'₁, hξ'⟩ := hA (W := Δ[0]) ⊥ (const z) (const z)
    (SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨p, q⟩, hq⟩ ↦ by
      rcases hq with ⟨-, hq⟩ | ⟨hp, -⟩
      · exact hq.elim
      · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hG m)
          (⟨p, hp⟩ : (A : SSet.{u}).obj m)).symm) rfl
  refine ⟨lift (𝟙 _) (toPt_o _) ▷ Δ[1] ≫ ξ', ?_, ?_, ?_⟩
  · rw [ι₀_comp_assoc, ξ'₀, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
  · rw [ι₁_comp_assoc, ξ'₁, CartesianMonoidalCategory.lift_snd_assoc, comp_const]
  · exact SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨p, e⟩ ↦
      ConcreteCategory.congr_hom (NatTrans.congr_app hξ' m)
        ((⟨(p.1, (toPt_o B).app m p.1), Or.inr ⟨p.2, trivial⟩⟩, e) :
          ((A.unionProd (⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) ⊗ Δ[1]).obj m)

section

variable [Quasicategory D] (j : C ⟶ P) (t : cone K ⟶ P) (F : P ⟶ D)

open mappingCylinder_o in
/-- The mapping cylinder of the arrows into a cone has a cocone at the value of the tip which,
on every cone carried to the tip of the end, is the cocone swept out by the cone. -/
theorem exists_tipCocone :
    ∃ ξ : (mappingCylinder_o (arrowsInto.tgt j t) : SSet.{u}) ⊗ Δ[1] ⟶ D,
      ι₀ ≫ ξ = arrowsInto.cylinderMap j t ≫ F ∧ ι₁ ≫ ξ = const (F.app _ (t.app _ (cone.tip K))) ∧
        ∀ (L : SSet.{u}) (ν : cone L ⟶ (mappingCylinder_o (arrowsInto.tgt j t) : SSet.{u})),
          cone.tipPart L ≤ (Subcomplex.range (top (arrowsInto.tgt j t)) ⊓ (cone.tipPart K).preimage
              ((mappingCylinder_o (arrowsInto.tgt j t)).ι ≫ snd _ _)).preimage ν →
            (IsColimitCylinder ((cone.base L ≫ ν) ▷ Δ[1] ≫ ξ) (F.app _ (t.app _ (cone.tip K))) ↔
              IsColimitCylinder (cone.body L ≫ ν ≫ arrowsInto.cylinderMap j t ≫ F)
                (F.app _ (t.app _ (cone.tip K)))) := by
  let φ := arrowsInto.tgt j t
  let ω := (mappingCylinder_o φ).ι ≫ snd _ _
  let G : (mappingCylinder_o φ : SSet.{u}) ⟶ D := arrowsInto.cylinderMap j t ≫ F
  let z : D _⦋0⦌ := F.app _ (t.app _ (cone.tip K))
  let U : (mappingCylinder_o φ : SSet.{u}).Subcomplex := Subcomplex.range (top φ)
  let p₀ := U ⊓ (cone.tipPart K).preimage ω
  have hG : p₀.ι ≫ G = const z := by
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨p, ⟨b, hb⟩, hp⟩ ↦ ?_
    subst hb
    show (top φ ≫ arrowsInto.cylinderMap j t ≫ F).app m b = _
    rw [← Category.assoc, arrowsInto.top_cylinderMap]
    refine (congrArg ((t ≫ F).app m) (cone.eq_tip_of_mem (x := b) hp)).trans ?_
    show (const (cone.tip K) ≫ t ≫ F : cone K ⟶ D).app m b = _
    rw [const_comp]
    rfl
  -- cocones extend from the tip of the end
  have hU : ExtendsCocones (p₀.preimage U.ι) (U.ι ≫ G) := by
    let h : (U : SSet.{u}) ⊗ Δ[1] ⟶ (U : SSet.{u}) := Subcomplex.lift
      ((U.ι ≫ ω) ▷ Δ[1] ≫ cone.push K ≫ top φ) (by rintro m - ⟨q, rfl⟩; exact ⟨_, rfl⟩)
    have h₀ : ι₀ ≫ h = 𝟙 _ := by
      rw [← cancel_mono U.ι]
      show ι₀ ≫ (U.ι ≫ ω) ▷ Δ[1] ≫ cone.push K ≫ top φ = 𝟙 _ ≫ U.ι
      rw [ι₀_comp_assoc, reassoc_of% cone.ι₀_push, Category.id_comp]
      refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨p, b, hb⟩ ↦ ?_
      subst hb
      rfl
    have hA : (p₀.preimage U.ι).unionProd Λ[1, Fin.last 1] ≤ (p₀.preimage U.ι).preimage h := by
      rintro m ⟨⟨p, hp⟩, e⟩ hq
      refine ⟨⟨_, rfl⟩, cone.tipPart_unionProd_le K m ?_⟩
      rcases hq with ⟨-, he⟩ | ⟨hp', -⟩
      exacts [Or.inl ⟨trivial, he⟩, Or.inr ⟨hp'.2, trivial⟩]
    exact fun {W} ↦ ExtendsCocones.of_deformation h h₀ hA _
  have hp₀ : ExtendsCocones p₀ G := fun {W} ↦ ExtendsCocones.trans inf_le_left hU
    (ExtendsCocones.of_deformation (push φ) (ι₀_push φ) (unionProd_le_preimage_push φ) G)
  obtain ⟨ξ, ξ₀, ξ₁, hξ⟩ := ExtendsCocones.exists_cylinder hp₀ hG
  refine ⟨ξ, ξ₀, ξ₁, fun L ν hν ↦ ?_⟩
  let ν' : (cone.tipPart L : SSet.{u}) ⟶ (p₀ : SSet.{u}) :=
    Subcomplex.lift ((cone.tipPart L).ι ≫ ν) (by rintro m - ⟨b, rfl⟩; exact hν m b.2)
  have hν' : (cone.tipPart L).ι ≫ ν = ν' ≫ p₀.ι := rfl
  let d : (cone.tipPart L : SSet.{u}) ⊗ Δ[1] ⟶ (cone.tipPart L : SSet.{u}) :=
    Subcomplex.lift ((cone.tipPart L).ι ▷ Δ[1] ≫ cone.push L) (by
      rintro m - ⟨p, rfl⟩
      exact cone.tipPart_unionProd_le L m (Or.inr ⟨p.1.2, trivial⟩))
  have hd : (cone.tipPart L).ι ▷ Δ[1] ≫ cone.push L = d ≫ (cone.tipPart L).ι := rfl
  have htip : (ν ≫ G).app _ (cone.tip L) = z := by
    have e : ((cone.tipPart L).ι ≫ ν ≫ G).app _ ⟨cone.tip L, fun _ ↦ rfl⟩ = z := by
      rw [reassoc_of% hν', hG, comp_const]
      exact const_app_vertex_o _ _
    exact e
  rw [comp_whiskerRight_assoc]
  show _ ↔ IsColimitCylinder (cone.body L ≫ ν ≫ G) z
  rw [← cone.base_push, Category.assoc]
  refine IsColimitCylinder.precomp_iff_of_extends
    (fun {W} ↦ ExtendsCocones.of_deformation (cone.push L) (cone.ι₀_push L)
      (cone.tipPart_unionProd_le L) (ν ≫ G)) (by rw [ι₀_comp_assoc, ξ₀])
    (by rw [ι₁_comp_assoc, ξ₁, comp_const])
    (by rw [← Category.assoc, cone.ι₀_push, Category.id_comp])
    (by rw [← Category.assoc, cone.ι₁_push, const_comp, htip]) ?_ _
  rw [← comp_whiskerRight_assoc, hν', comp_whiskerRight_assoc, hξ, comp_const,
    reassoc_of% hd, reassoc_of% hν', hG, comp_const, comp_const]

open mappingCylinder_o in
/-- Over the base of a cone a cocone on the mapping cylinder of arrows is a colimit on the end
exactly when it is one on the start, if the values on the base are pointwise left extended. -/
theorem precomp_end_iff_start [Quasicategory P] {z : D _⦋0⦌}
    (hF : ∀ v : K _⦋0⦌, IsColimitCylinder
      (arrowsInto.cyl j (const ((cone.base K ≫ t).app _ v) : (Δ[0] : SSet.{u}) ⟶ P) ≫ F)
      (F.app _ ((cone.base K ≫ t).app _ v)))
    {ξ : (mappingCylinder_o (arrowsInto.tgt j t) : SSet.{u}) ⊗ Δ[1] ⟶ D}
    (ξ₀ : ι₀ ≫ ξ = arrowsInto.cylinderMap j t ≫ F) (ξ₁ : ι₁ ≫ ξ = const z) :
    IsColimitCylinder ((cone.base K ≫ top (arrowsInto.tgt j t)) ▷ Δ[1] ≫ ξ) z ↔
      IsColimitCylinder ((arrowsInto.reindex (cone.base K) rfl ≫
        start (arrowsInto.tgt j t)) ▷ Δ[1] ≫ ξ) z := by
  let φ := arrowsInto.tgt j (cone.base K ≫ t)
  let ψ := arrowsInto.mapCylinder (j := j) (t := t) (cone.base K) rfl
  have hψ₀ : ι₀ ≫ ψ ▷ Δ[1] ≫ ξ = arrowsInto.cylinderMap j (cone.base K ≫ t) ≫ F := by
    rw [ι₀_comp_assoc, ξ₀, ← Category.assoc, arrowsInto.mapCylinder_cylinderMap]
  have hψ₁ : ι₁ ≫ ψ ▷ Δ[1] ≫ ξ = const z := by rw [ι₁_comp_assoc, ξ₁, comp_const]
  have hstart := IsColimitCylinder.precomp_iff_of_rlp hψ₁ (start φ)
    (coconeSpace_o.rlp_reindex_of_extension _ _ fun n a ↦ by
      rw [hψ₀]
      exact arrowsInto.extendsCocones_range_start j F (cone.base K ≫ t) hF ∂Δ[n] a)
  have htop := IsColimitCylinder.precomp_iff_of_rlp hψ₁ (top φ)
    (mappingCylinder_o.rlp_reindex_top _ _)
  rw [← comp_whiskerRight_assoc] at hstart htop
  rw [arrowsInto.top_mapCylinder] at htop
  rw [arrowsInto.start_mapCylinder] at hstart
  exact htop.trans hstart.symm

open arrowsInto in
/-- The arrows into a cone move to those into its tip, over `C` and by a homotopy over `C`.  If
over every object of `C` the arrows into a part are weakly equivalent to all of them, so are they
to those into the tip, as base changes along the slices under the objects. -/
theorem exists_pushTip [Quasicategory C] [Quasicategory P] :
    ∃ (H : (arrowsInto j t : SSet.{u}) ⊗ Δ[1] ⟶ (arrowsInto j t : SSet.{u}))
      (q : (arrowsInto j t : SSet.{u}) ⟶
        (arrowsInto j ((const (cone.tip K) : (Δ[0] : SSet.{u}) ⟶ cone K) ≫ t) : SSet.{u})),
      ι₀ ≫ H = 𝟙 _ ∧ H ≫ src j t = fst _ _ ≫ src j t ∧
        q ≫ reindex (j := j) (t := t) (const (cone.tip K)) rfl = ι₁ ≫ H ∧
        ∀ {L : SSet.{u}} (b : L ⟶ cone K),
          (∀ c : (Δ[0] : SSet.{u}) ⟶ C, Canon.IsWeakEquivalence
            (vertexFibreMap (reindex (j := j) (t := t) b rfl) (reindex_src _ _) c)) →
          ∀ c : (Δ[0] : SSet.{u}) ⟶ C, Canon.IsWeakEquivalence
            (baseChange.map (coconeSpace_o.apex c)
              (π := (reindex (j := j) (t := t) b rfl ≫ q) ≫ src j _)
              (reindex (j := j) (t := t) b rfl ≫ q) rfl) := by
  let A : SSet.{u} := arrowsInto j t
  let tipMap : (Δ[0] : SSet.{u}) ⟶ cone K := const (cone.tip K)
  let AX : SSet.{u} := arrowsInto j (tipMap ≫ t)
  let r : AX ⟶ A := reindex tipMap rfl
  obtain ⟨H, H₀, Hsrc, Htgt⟩ :=
    exists_deformation (j := j) (t := t) (cone.push K) (cone.ι₀_push K)
  have : Mono r := by
    have : ∀ m, Mono (r.app m) := fun m ↦ (mono_iff_injective _).2 fun _ _ h ↦
      reindex_injective_of_snd _ rfl h (eq_of_stdSimplex_zero _ _)
    exact NatTrans.mono_of_mono_app _
  have toTip : ∀ {W : SSet.{u}} (w : W ⟶ A) (_ : w ≫ tgt j t = const (cone.tip K)),
      ∃ q : W ⟶ AX, q ≫ r = w := fun {W} w hw' ↦ by
    refine ⟨ofCyl (j := j) (t := tipMap ≫ t) (w ≫ src j t) (toPt_o W) (w ▷ Δ[1] ≫ cyl j t)
      (by rw [ι₀_comp_assoc, ι₀_cyl, Category.assoc])
      (by rw [ι₁_comp_assoc, ι₁_cyl, reassoc_of% hw', ← Category.assoc, comp_const]),
      arrowsInto.hom_ext ?_ ?_ ?_⟩
    · rw [Category.assoc, reindex_src, ofCyl_src]
    · rw [Category.assoc, reindex_tgt, ← Category.assoc, ofCyl_tgt, hw', comp_const]
    · rw [comp_whiskerRight_assoc, reindex_cyl, ofCyl_cyl]
  obtain ⟨q, hq⟩ := toTip (ι₁ ≫ H) (by
    rw [Category.assoc, Htgt, ι₁_comp_assoc, cone.ι₁_push, comp_const])
  have hqsrc : q ≫ src j (tipMap ≫ t) = src j t := by
    show q ≫ r ≫ src j t = _
    rw [reassoc_of% hq, Hsrc, ι₁_fst_assoc]
  refine ⟨H, q, H₀, Hsrc, hq, fun {L} b hw c ↦ ?_⟩
  let rb : (arrowsInto j (b ≫ t) : SSet.{u}) ⟶ A := reindex b rfl
  have hv : (rb ≫ q) ≫ src j (tipMap ≫ t) = src j (b ≫ t) := by
    rw [Category.assoc, hqsrc, reindex_src]
  -- fibrewise the push is inverse to the inclusion of the tip
  refine isWeakEquivalence_baseChange_map_of_vertexFibreMap _ hv c ?_
    (isWeakEquivalence_fibreInclusion c) (isWeakEquivalence_fibreInclusion c)
  have eq₁ : vertexFibreMap (rb ≫ q) hv c =
      vertexFibreMap rb (reindex_src _ _) c ≫ vertexFibreMap q hqsrc c :=
    (cancel_mono (vertexFibre (src j (tipMap ≫ t)) c).ι).1 (SSet.hom_ext fun _ ↦ rfl)
  rw [eq₁]
  refine (hw c).comp ?_
  let FA := vertexFibre (src j t) c
  let FX := vertexFibre (src j (tipMap ≫ t)) c
  obtain ⟨HX, hHX⟩ := toTip (r ▷ Δ[1] ≫ H) (by
    rw [Category.assoc, Htgt, ← comp_whiskerRight_assoc, reindex_tgt, comp_whiskerRight_assoc]
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_
    exact (cone.eq_tip_of_mem (cone.tipPart_unionProd_le K m
      (Or.inr ⟨fun _ ↦ rfl, trivial⟩))).trans rfl)
  have hsX : HX ≫ src j (tipMap ≫ t) = fst _ _ ≫ src j (tipMap ≫ t) := by
    show HX ≫ r ≫ src j t = _
    rw [reassoc_of% hHX, Hsrc, CartesianMonoidalCategory.whiskerRight_fst_assoc, reindex_src]
  let KA : (FA : SSet.{u}) ⊗ Δ[1] ⟶ (FA : SSet.{u}) := Subcomplex.lift (FA.ι ▷ Δ[1] ≫ H) (by
    rintro m - ⟨⟨⟨a, y, hy⟩, e⟩, rfl⟩
    exact ⟨y, hy.trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app Hsrc m) ((a, e) : (A ⊗ Δ[1]).obj m)).symm⟩)
  let KX : (FX : SSet.{u}) ⊗ Δ[1] ⟶ (FX : SSet.{u}) := Subcomplex.lift (FX.ι ▷ Δ[1] ≫ HX) (by
    rintro m - ⟨⟨⟨a, y, hy⟩, e⟩, rfl⟩
    exact ⟨y, hy.trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app hsX m) ((a, e) : (AX ⊗ Δ[1]).obj m)).symm⟩)
  refine Canon.IsWeakEquivalence.of_isHomotopic (g := vertexFibreMap r (reindex_src _ _) c)
    (.symm (.of_homotopy KA ?_ ?_)) (.symm (.of_homotopy KX ?_ ?_))
  · rw [← cancel_mono FA.ι, Category.assoc]
    show ι₀ ≫ FA.ι ▷ Δ[1] ≫ H = _
    rw [ι₀_comp_assoc, H₀, Category.comp_id, Category.id_comp]
  · rw [← cancel_mono FA.ι, Category.assoc]
    show ι₁ ≫ FA.ι ▷ Δ[1] ≫ H = FA.ι ≫ q ≫ r
    rw [ι₁_comp_assoc, hq]
  · rw [← cancel_mono FX.ι, Category.assoc, ← cancel_mono r]
    show (ι₀ ≫ FX.ι ▷ Δ[1] ≫ HX) ≫ r = (𝟙 _ ≫ FX.ι) ≫ r
    simp only [Category.assoc, Category.id_comp]
    rw [ι₀_comp_assoc, hHX, ι₀_comp_assoc, H₀, Category.comp_id]
  · rw [← cancel_mono FX.ι, Category.assoc, ← cancel_mono r]
    show (ι₁ ≫ FX.ι ▷ Δ[1] ≫ HX) ≫ r = (FX.ι ≫ r ≫ q) ≫ r
    simp only [Category.assoc]
    rw [ι₁_comp_assoc, hHX, ι₁_comp_assoc, hq]

open arrowsInto in
/-- A cocone on the arrows into a cone is a colimit on those into a part of it exactly when it is
one on those into the tip, if over every object of `C` the former are weakly equivalent to the
whole. -/
theorem precomp_base_iff_tip [Quasicategory C] [Quasicategory P] {z : D _⦋0⦌}
    {L : SSet.{u}} (b : L ⟶ cone K) (hw : ∀ c : (Δ[0] : SSet.{u}) ⟶ C, Canon.IsWeakEquivalence
      (vertexFibreMap (reindex (j := j) (t := t) b rfl) (reindex_src _ _) c))
    {ξ : (arrowsInto j t : SSet.{u}) ⊗ Δ[1] ⟶ D}
    (ξ₀ : ι₀ ≫ ξ = src j t ≫ j ≫ F) (ξ₁ : ι₁ ≫ ξ = const z) :
    IsColimitCylinder (reindex (j := j) (t := t) b rfl ▷ Δ[1] ≫ ξ) z ↔
      IsColimitCylinder
        (reindex (j := j) (t := t) (const (cone.tip K) : (Δ[0] : SSet.{u}) ⟶ cone K) rfl ▷ Δ[1] ≫ ξ)
        z := by
  let A : SSet.{u} := arrowsInto j t
  let rb : (arrowsInto j (b ≫ t) : SSet.{u}) ⟶ A := reindex b rfl
  obtain ⟨H, q, H₀, Hsrc, hq, hfib⟩ := exists_pushTip j t
  -- push the arrows into the diagram to the tip
  have e₁ : (rb ▷ Δ[1] ≫ H) ≫ ι₀ ≫ ξ = fst _ _ ≫ rb ≫ src j t ≫ j ≫ F := by
    rw [Category.assoc, ξ₀, reassoc_of% Hsrc, CartesianMonoidalCategory.whiskerRight_fst_assoc]
  have htrack : ∀ v, IsEquivalenceEdge_o (Edge.mk'
      ((ι₀ ≫ ξ).app (op ⦋1⦌) ((rb ▷ Δ[1] ≫ H).app _
        ((arrowsInto j (b ≫ t) : SSet.{u}).σ 0 v, stdSimplex.objMk₁ 1)))) :=
    isEquivalenceEdge_of_constant_track _ _ _ e₁
  have hhom := IsColimitCylinder.precomp_iff_of_homotopy ξ₁ (rb ▷ Δ[1] ≫ H) htrack
  rw [ι₀_comp_assoc, ι₁_comp_assoc, H₀, Category.comp_id] at hhom
  refine hhom.trans ?_
  rw [← hq, ← Category.assoc rb q _, comp_whiskerRight_assoc]
  exact IsColimitCylinder.precomp_iff_over (isRightFibration_src _) (rb ≫ q) (hfib b hw)
    (by rw [ι₁_comp_assoc, ξ₁, comp_const])

end

open arrowsInto in
/-- A map which at the values of a cocone is a pointwise left extension along `j` carries the
cocone to a colimit cocone exactly when it is one at its cone point, if the arrows from each
object of `C` into the diagram are weakly equivalent to those into the cocone. -/
theorem isColimitCylinder_comp_iff_of_pointwise [Quasicategory C] [Quasicategory P] [Quasicategory D]
    (j : C ⟶ P) (F : P ⟶ D) {k : K ⊗ Δ[1] ⟶ P} {x : P _⦋0⦌} (hk : ι₁ ≫ k = const x)
    (hK : ∀ v : K _⦋0⦌, IsColimitCylinder
      (cyl j (const ((ι₀ ≫ k).app _ v) : (Δ[0] : SSet.{u}) ⟶ P) ≫ F)
      (F.app _ ((ι₀ ≫ k).app _ v)))
    (hw : ∀ c : (Δ[0] : SSet.{u}) ⟶ C, Canon.IsWeakEquivalence
      (vertexFibreMap (reindex (j := j) (t := cone.desc k x hk) (cone.base K) rfl)
        (reindex_src _ _) c)) :
    IsColimitCylinder (k ≫ F) (F.app _ x) ↔
      IsColimitCylinder (cyl j (const x : (Δ[0] : SSet.{u}) ⟶ P) ≫ F) (F.app _ x) := by
  let t : cone K ⟶ P := cone.desc k x hk
  have ht : t.app _ (cone.tip K) = x := cone.desc_tip k x hk
  have hbase : cone.base K ≫ t = ι₀ ≫ k := by rw [Category.assoc, cone.body_desc]
  obtain ⟨ξ, ξ₀, ξ₁, key⟩ := exists_tipCocone j t F
  rw [ht] at ξ₁ key
  have hK₁ := key K (mappingCylinder_o.top (tgt j t)) fun m b hb ↦ ⟨⟨b, rfl⟩, hb⟩
  rw [reassoc_of% top_cylinderMap, ← Category.assoc (cone.body K), cone.body_desc] at hK₁
  refine hK₁.symm.trans ((precomp_end_iff_start j t F (by rw [hbase]; exact hK) ξ₀ ξ₁).trans ?_)
  let r := reindex (j := j) (t := t) (const (cone.tip K) : (Δ[0] : SSet.{u}) ⟶ cone K) rfl
  rw [comp_whiskerRight_assoc]
  refine (precomp_base_iff_tip j t F (cone.base K) hw
    (by rw [ι₀_comp_assoc, ξ₀, reassoc_of% start_cylinderMap])
    (by rw [ι₁_comp_assoc, ξ₁, comp_const])).trans ?_
  let tipMap : (Δ[0] : SSet.{u}) ⟶ cone K := const (cone.tip K)
  let N : SSet.{u} := arrowsInto j (tipMap ≫ t)
  let ν : cone N ⟶ (mappingCylinder_o (tgt j t) : SSet.{u}) :=
    Subcomplex.lift (lift (cone.map r) (const (cone.tip K))) (by
      rintro m - ⟨b, rfl⟩ h
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app (reindex_tgt tipMap rfl) m)
        (ConeSimplex.below b h)).trans rfl)
  have hν := key N ν fun m b hb ↦
    ⟨⟨(const (cone.tip K) : cone N ⟶ cone K).app m b, Subtype.ext (Prod.ext
      (cone.eq_tip_of_mem (x := (ν.app m b).1.1) hb).symm rfl)⟩, fun _ ↦ rfl⟩
  have e₁ : cone.base N ≫ ν = r ≫ mappingCylinder_o.start (tgt j t) :=
    (cancel_mono (mappingCylinder_o (tgt j t)).ι).1 (CartesianMonoidalCategory.hom_ext _ _ rfl (by
      show cone.base N ≫ const (cone.tip K) = r ≫ tgt j t
      rw [reindex_tgt, comp_const, comp_const]))
  have e₂ : cone.body N ≫ ν ≫ cylinderMap j t ≫ F = cyl j (tipMap ≫ t) ≫ F := by
    have : cone.body N ≫ ν = mappingCylinder_o.body (tgt j (tipMap ≫ t)) ≫ mapCylinder tipMap rfl :=
      (cancel_mono (mappingCylinder_o (tgt j t)).ι).1
        (CartesianMonoidalCategory.hom_ext _ _ rfl rfl)
    rw [reassoc_of% this, ← Category.assoc (mapCylinder _ _), mapCylinder_cylinderMap,
      reassoc_of% body_cylinderMap]
  rw [e₁, e₂, comp_whiskerRight_assoc] at hν
  refine hν.trans ((fun u (hu : u = const x) ↦ ?_) (tipMap ≫ t) (by rw [const_comp, ht]) :
    IsColimitCylinder (cyl j (tipMap ≫ t) ≫ F) (F.app _ x) ↔ _)
  subst hu
  exact Iff.rfl

open arrowsInto in
/-- A map which at the values of a cocone and at its cone point is a pointwise left extension
along `j` carries the cocone to a colimit cocone, if the arrows from each object of `C` into the
diagram are weakly equivalent to those into the cocone. -/
theorem isColimitCylinder_comp_of_pointwise [Quasicategory C] [Quasicategory P] [Quasicategory D]
    (j : C ⟶ P) (F : P ⟶ D) {k : K ⊗ Δ[1] ⟶ P} {x : P _⦋0⦌} (hk : ι₁ ≫ k = const x)
    (hx : IsColimitCylinder (cyl j (const x : (Δ[0] : SSet.{u}) ⟶ P) ≫ F) (F.app _ x))
    (hK : ∀ v : K _⦋0⦌, IsColimitCylinder
      (cyl j (const ((ι₀ ≫ k).app _ v) : (Δ[0] : SSet.{u}) ⟶ P) ≫ F)
      (F.app _ ((ι₀ ≫ k).app _ v)))
    (hw : ∀ c : (Δ[0] : SSet.{u}) ⟶ C, Canon.IsWeakEquivalence
      (vertexFibreMap (reindex (j := j) (t := cone.desc k x hk) (cone.base K) rfl)
        (reindex_src _ _) c)) :
    IsColimitCylinder (k ≫ F) (F.app _ x) :=
  (isColimitCylinder_comp_iff_of_pointwise j F hk hK hw).2 hx

end SSet
