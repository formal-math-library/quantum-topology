/-
Gluings read from thickened spines have no reversed edge.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.ClassNames
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.SingularClasses
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.TripleLines

/-!
# The edges of a gluing read from a thickened spine

An edge of a tetrahedron of a gluing read from a spine is an arc at a node, in one region, and its
two ends are the sides of that region in the classes at the node that avoid the two faces opposite
them.  Along a triple line the sides in a class avoiding one wing keep their names.  So the name
of the side at the first end is an invariant of oriented edges which reversal changes.

## Main results

* `Canon.GluingSpines.IsReading.hasNoReversedEdge`: no edge is glued to itself reversed.
-/

noncomputable section

open Set Geometry
open Canon.Ends

namespace Canon.GluingSpines

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} {c : Finset E → E} {A : Set E}

omit [DecidableEq E] in
/-- The class around a smaller face contains the class around a larger one when they meet. -/
theorem IsClassAt.subset_of_mem {s t σ : Finset E} {S U : Set (Finset E)}
    (hS : IsClassAt K A t S) (hU : IsClassAt K A s U) (hst : s ⊆ t) (h : σ ∈ S) (h' : σ ∈ U) :
    S ⊆ U := by
  rw [(hS.eq_outerClass h).2, (hU.eq_outerClass h').2]
  exact outerClass_subset hst

namespace IsThickened

variable (hT : IsThickened K c A)
include hT

/-- A face of a triangle at a vertex. -/
theorem insert_mem_faces {q : E} {f : Finset E} (hf : f ∈ linkEdges hT.spine.finite q) :
    insert q f ∈ (restrict K A).faces ∧ (insert q f).card = 3 :=
  ((mem_trianglesAt _).1 (insert_mem_trianglesAt _ hf)).1

/-- Along an arc of a link the sides in one class have one name. -/
theorem name_eq_of_linked (hfull : IsFullSingular hT.spine.finite)
    {name : Finset E → Set (Finset E) → Bool}
    (hname : ∀ s ∈ (restrict K A).faces, ¬ ↑s ⊆ singularSet hT.spine.finite →
      ∀ t ∈ (restrict K A).faces, s ⊆ t → ∀ S U, IsClassAt K A t S → IsClassAt K A s U →
        S ⊆ U → name t S = name s U)
    {q : E} (hq : {q} ∈ (restrict K A).faces) {W : Set (Finset E)} (hW : IsClassAt K A {q} W)
    {f g : Finset E} (hf : f ∈ linkEdges hT.spine.finite q)
    (hfg : ArcLinked (linkEdges hT.spine.finite q) f g)
    {S S' : Set (Finset E)} (hS : IsClassAt K A (insert q f) S) (hSW : S ⊆ W)
    (hS' : IsClassAt K A (insert q g) S') (hS'W : S' ⊆ W) :
    name (insert q f) S = name (insert q g) S' := by
  induction hfg generalizing S' with
  | refl =>
    rw [hT.sides_ne {q} _ hq (hT.insert_mem_faces hf).1 (hT.insert_mem_faces hf).2 (by simp)
      W S S' hW hS hS' hSW hS'W]
  | @tail p g' hfp hpg ih =>
    obtain ⟨hp, hg, x, hxp, hxg, hdeg⟩ := hpg
    set t₁ := insert q p
    set t₂ := insert q g'
    obtain ⟨ht₁, -⟩ := hT.insert_mem_faces hp
    obtain ⟨ht₂, -⟩ := hT.insert_mem_faces hg
    have hsub₁ : {q, x} ⊆ t₁ := by simp [t₁, Finset.insert_subset_iff, hxp]
    have hsub₂ : {q, x} ⊆ t₂ := by simp [t₂, Finset.insert_subset_iff, hxg]
    have he : {q, x} ∈ (restrict K A).faces :=
      (restrict K A).down_closed ht₁ hsub₁ (Finset.insert_nonempty _ _)
    have hxq : x ≠ q := fun h ↦ ((mem_linkEdges _).1 hp).1 (h ▸ hxp)
    have hreg : ¬ ↑({q, x} : Finset E) ⊆ singularSet hT.spine.finite := fun h ↦
      (Finset.mem_filter.1 ((mem_branchVertices_iff hT.spine hq).2
        ⟨hxq, isSingularEdge_of_subset hT.spine hfull he (Finset.card_pair hxq.symm) h⟩)).2 hdeg
    obtain ⟨Z, ⟨hZ, hS'Z⟩, -⟩ := hS'.existsUnique_superset hsub₂
    obtain ⟨σ, hσ⟩ := hS'.nonempty
    have hZW : Z ⊆ W := hZ.subset_of_mem hW (by simp) (hS'Z hσ) (hS'W hσ)
    obtain ⟨S₁, ⟨hS₁, hS₁Z⟩, -⟩ := hT.existsUnique_subclass he hreg ht₁ hsub₁ hZ
    rw [ih hS₁ (hS₁Z.trans hZW), hname _ he hreg _ ht₁ hsub₁ S₁ Z hS₁ hZ hS₁Z,
      hname _ he hreg _ ht₂ hsub₂ S' Z hS' hZ hS'Z]

/-- The class at an inner point of a triple line over a class at an edge avoiding a wing avoids
the arc of that wing. -/
theorem avoids_arc {w : E} {e m : Finset E} {V W : Set (Finset E)}
    (he : IsSingularEdge hT.spine.finite e) (hwe : w ∈ e)
    (h2 : IsSpineLink (linkEdges hT.spine.finite w) 2)
    (hVm : ∀ t ∈ trianglesAt hT.spine.finite e, Bounds V t ↔ t ≠ m)
    (hW : IsClassAt K A {w} W) (hVW : V ⊆ W) :
    ∀ g ∈ linkEdges hT.spine.finite w, (Bounds W (insert w g) ↔
      ¬ ArcLinked (linkEdges hT.spine.finite w) (m.erase w) g) := by
  have hw : {w} ∈ (restrict K A).faces := (restrict K A).down_closed he.1
    (Finset.singleton_subset_iff.2 hwe) (Finset.singleton_nonempty w)
  obtain ⟨f, hf, hfW⟩ := (hT.vertex_two w hw h2).2 W hW
  obtain ⟨y, hy⟩ := Finset.card_eq_one.1
    (show (e.erase w).card = 1 by rw [Finset.card_erase_of_mem hwe, he.2.1])
  have hey : ({w, y} : Finset E) = e := by rw [← Finset.insert_erase hwe, hy]
  have hyw : y ≠ w := Finset.ne_of_mem_erase (hy ▸ Finset.mem_singleton_self y)
  obtain ⟨h, ⟨hyh, hfh⟩, -⟩ := h2.existsUnique_edge_at rfl
    ((mem_branchVertices_iff hT.spine hw).2 ⟨hyw, hey.symm ▸ he⟩) hf
  have hh := ArcLinked.mem hfh hf
  have ht : insert w h ∈ trianglesAt hT.spine.finite e := (mem_trianglesAt _).2
    ⟨hT.insert_mem_faces hh, by simp [← hey, Finset.insert_subset_iff, hyh]⟩
  have hm : insert w h = m := by_contra fun hne ↦ by
    obtain ⟨σ, hσ, hts⟩ := (hVm _ ht).2 hne
    exact (hfW h hh).1 ⟨σ, hVW hσ, hts⟩ hfh
  intro g hg
  rw [hfW g hg, ← hm, Finset.erase_insert ((mem_linkEdges _).1 hh).1]
  exact not_congr ⟨fun h' ↦ (ArcLinked.symm hfh).trans h', fun h' ↦ hfh.trans h'⟩

/-- Along a triple line the sides in classes avoiding linked wings keep their names. -/
theorem exists_carried_side (hfull : IsFullSingular hT.spine.finite)
    {name : Finset E → Set (Finset E) → Bool}
    (hname : ∀ s ∈ (restrict K A).faces, ¬ ↑s ⊆ singularSet hT.spine.finite →
      ∀ t ∈ (restrict K A).faces, s ⊆ t → ∀ S U, IsClassAt K A t S → IsClassAt K A s U →
        S ⊆ U → name t S = name s U)
    {e₀ τ₀ m₀ : Finset E} (hm₀ : IsWing hT.spine.finite (e₀, m₀)) (hne : m₀ ≠ τ₀)
    {V₀ S₀ : Set (Finset E)} (hV₀ : IsClassAt K A e₀ V₀)
    (hV₀m : ∀ t ∈ trianglesAt hT.spine.finite e₀, Bounds V₀ t ↔ t ≠ m₀)
    (hS₀ : IsClassAt K A τ₀ S₀) (hS₀V : S₀ ⊆ V₀) {p : Finset E × Finset E}
    (h : WingLinked hT.spine.finite (e₀, τ₀) p) :
    ∃ m V S, IsWing hT.spine.finite (p.1, m) ∧ WingLinked hT.spine.finite (e₀, m₀) (p.1, m) ∧
      m ≠ p.2 ∧ IsClassAt K A p.1 V ∧
      (∀ t ∈ trianglesAt hT.spine.finite p.1, Bounds V t ↔ t ≠ m) ∧
      IsClassAt K A p.2 S ∧ S ⊆ V ∧ name p.2 S = name τ₀ S₀ := by
  induction h with
  | refl => exact ⟨m₀, V₀, S₀, hm₀, .refl, hne, hV₀, hV₀m, hS₀, hS₀V, rfl⟩
  | @tail p p' _ hstep ih =>
    obtain ⟨m, V, S, hm, hml, hmne, hV, hVm, hS, hSV, hname₀⟩ := ih
    obtain ⟨e, τ⟩ := p
    obtain ⟨e', τ'⟩ := p'
    obtain ⟨⟨he, he2, he3, hτ⟩, ⟨he', he'2, he'3, hτ'⟩, hee', w, hwe, hwe', hbr, harc⟩ := hstep
    simp only at *
    have hsing : IsSingularEdge hT.spine.finite e := ⟨he, he2, he3⟩
    have hsing' : IsSingularEdge hT.spine.finite e' := ⟨he', he'2, he'3⟩
    have hw : {w} ∈ (restrict K A).faces := (restrict K A).down_closed he
      (Finset.singleton_subset_iff.2 hwe) (Finset.singleton_nonempty w)
    obtain ⟨n, hn⟩ := hT.spine.link w hw
    obtain rfl : n = 2 := hn.card_branch.symm.trans hbr
    have hpair : ∀ {e}, IsSingularEdge hT.spine.finite e → w ∈ e → ∃ y,
        y ∈ branchVertices (linkEdges hT.spine.finite w) ∧ e = {w, y} := fun {e} he hwe ↦ by
      obtain ⟨y, hy⟩ := Finset.card_eq_one.1
        (show (e.erase w).card = 1 by rw [Finset.card_erase_of_mem hwe, he.2.1])
      have hey : ({w, y} : Finset E) = e := by rw [← Finset.insert_erase hwe, hy]
      exact ⟨y, (mem_branchVertices_iff hT.spine hw).2
        ⟨Finset.ne_of_mem_erase (hy ▸ Finset.mem_singleton_self y), hey.symm ▸ he⟩, hey.symm⟩
    obtain ⟨y, hy, hey⟩ := hpair hsing hwe
    obtain ⟨y', hy', hey'⟩ := hpair hsing' hwe'
    have hin : ∀ {e t}, w ∈ e → t ∈ trianglesAt hT.spine.finite e →
        w ∈ t ∧ t.erase w ∈ linkEdges hT.spine.finite w := fun hwe ht ↦
      ⟨((mem_trianglesAt _).1 ht).2 hwe,
        erase_mem_linkEdges_of_mem _ ht (((mem_trianglesAt _).1 ht).2 hwe)⟩
    have hmt : m ∈ trianglesAt hT.spine.finite e := hm.2.2.2
    obtain ⟨hwm, hmΓ⟩ := hin hwe hmt
    obtain ⟨f', ⟨hy'f, hmf'⟩, -⟩ := hn.existsUnique_edge_at rfl hy' hmΓ
    have hf' := ArcLinked.mem hmf' hmΓ
    set m' := insert w f'
    have hm' : m' ∈ trianglesAt hT.spine.finite e' := (mem_trianglesAt _).2
      ⟨hT.insert_mem_faces hf', by simp [m', hey', Finset.insert_subset_iff, hy'f]⟩
    have herase : m'.erase w = f' := Finset.erase_insert ((mem_linkEdges _).1 hf').1
    have hwing : IsWing hT.spine.finite (e', m') := ⟨he', he'2, he'3, hm'⟩
    have hstep' : WingStep hT.spine.finite (e, m) (e', m') :=
      ⟨hm, hwing, hee', w, hwe, hwe', hbr, herase.symm ▸ hmf'⟩
    obtain ⟨hwτ, hτΓ⟩ := hin hwe hτ
    obtain ⟨hwτ', -⟩ := hin hwe' hτ'
    have hyin : ∀ {t}, t ∈ trianglesAt hT.spine.finite e → y ∈ t.erase w := fun ht ↦
      Finset.mem_erase.2 ⟨((mem_branchVertices_iff hT.spine hw).1 hy).1,
        ((mem_trianglesAt _).1 ht).2 (hey ▸ by simp)⟩
    have hne' : m' ≠ τ' := fun h ↦ hmne <| by
      have h1 := hn.eq_of_linked_at (by omega) hy hmΓ (hyin hmt) (hyin hτ)
        (hmf'.trans (herase ▸ h ▸ ArcLinked.symm harc))
      rw [← Finset.insert_erase hwm, h1, Finset.insert_erase hwτ]
    obtain ⟨V', ⟨hV', hV'm⟩, -⟩ := existsUnique_avoiding hT hsing' hm'
    obtain ⟨W, ⟨hW, hVW⟩, -⟩ := hV.existsUnique_superset (Finset.singleton_subset_iff.2 hwe)
    obtain ⟨W', ⟨hW', hVW'⟩, -⟩ := hV'.existsUnique_superset (Finset.singleton_subset_iff.2 hwe')
    obtain rfl : W = W' := by
      refine ((hT.vertex_two w hw hn).1 _ hmΓ).unique
        ⟨hW, hT.avoids_arc hsing hwe hn hVm hW hVW⟩ ⟨hW', fun g hg ↦ ?_⟩
      rw [hT.avoids_arc hsing' hwe' hn hV'm hW' hVW' g hg, herase]
      exact not_congr ⟨fun h ↦ hmf'.trans h, fun h ↦ (ArcLinked.symm hmf').trans h⟩
    obtain ⟨S', hS', hS'V⟩ := (bounds_iff_exists_subset hV' ((mem_trianglesAt _).1 hτ').2).1
      ((hV'm τ' hτ').2 hne'.symm)
    refine ⟨m', V', S', hwing, hml.tail hstep', hne', hV', hV'm, hS', hS'V, ?_⟩
    rw [← hname₀]
    have key := hT.name_eq_of_linked hfull hname hw hW hτΓ harc (S := S) (S' := S')
    rw [Finset.insert_erase hwτ, Finset.insert_erase hwτ'] at key
    exact (key hS (hSV.trans hVW) hS' (hS'V.trans hVW')).symm

end IsThickened

section Reading

variable {σ : Type} (hT : IsThickened K c A) {g : TetrahedralGluing σ} {η : σ → E}
  {germ : σ → Fin 4 → E}

/-- At a node the link has four branch vertices. -/
theorem IsReading.link_four (h : IsReading hT.spine.finite g η germ) (t : σ) :
    {η t} ∈ (restrict K A).faces ∧
      IsSpineLink (linkEdges hT.spine.finite (η t)) 4 := by
  obtain ⟨hq, hcard⟩ := h.node_bijOn.mapsTo (mem_univ t)
  obtain ⟨n, hn⟩ := hT.spine.link _ hq
  obtain rfl : n = 4 := hn.card_branch.symm.trans hcard
  exact ⟨hq, hn⟩

/-- The triple line towards a face starts with a singular edge. -/
theorem IsReading.isSingularEdge_germ (h : IsReading hT.spine.finite g η germ) (t : σ)
    (a : Fin 4) : germ t a ≠ η t ∧ IsSingularEdge hT.spine.finite {η t, germ t a} :=
  (mem_branchVertices_iff hT.spine (h.link_four hT t).1).1
    (Finset.mem_coe.1 ((h.germ_bijOn t).mapsTo (mem_univ a)))

/-- Between any two faces at a node there is a wing. -/
theorem IsReading.exists_isWingAt (h : IsReading hT.spine.finite g η germ) (t : σ) {a b : Fin 4}
    (hab : a ≠ b) : ∃ τ, IsWingAt hT.spine.finite η germ t a b τ := by
  obtain ⟨-, hn⟩ := h.link_four hT t
  have ha := Finset.mem_coe.1 ((h.germ_bijOn t).mapsTo (mem_univ a))
  obtain ⟨other, hbij, hother⟩ := hn.arcEnds_at rfl ha
  obtain ⟨f, hf, hfb⟩ := hbij.surjOn (Finset.mem_coe.2 (Finset.mem_erase.2
    ⟨fun he ↦ hab ((h.germ_bijOn t).injOn (mem_univ a) (mem_univ b) he.symm),
      Finset.mem_coe.1 ((h.germ_bijOn t).mapsTo (mem_univ b))⟩))
  obtain ⟨hfΓ, haf⟩ := Finset.mem_filter.1 hf
  refine ⟨insert (η t) f, (mem_trianglesAt _).2
    ⟨hT.insert_mem_faces hfΓ, by simp [Finset.insert_subset_iff, haf]⟩, ?_⟩
  rw [Finset.erase_insert ((mem_linkEdges _).1 hfΓ).1, hother f hf, hfb]

/-- A class at a node avoiding the face `i` reaches a wing when neither of its faces is `i`. -/
theorem IsReading.bounds_iff (h : IsReading hT.spine.finite g η germ) {t : σ} {i a b : Fin 4}
    {U : Set (Finset E)}
    (hU : ∀ f ∈ linkEdges hT.spine.finite (η t),
      (Bounds U (insert (η t) f) ↔ germ t i ∉ arcEnds (linkEdges hT.spine.finite (η t)) f))
    {τ : Finset E} (hτ : IsWingAt hT.spine.finite η germ t a b τ) :
    Bounds U τ ↔ i ≠ a ∧ i ≠ b := by
  have hq : η t ∈ τ := ((mem_trianglesAt _).1 hτ.1).2 (by simp)
  rw [← Finset.insert_erase hq, hU _ (erase_mem_linkEdges_of_mem _ hτ.1 hq), hτ.2]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  exact and_congr ((h.germ_bijOn t).injOn.eq_iff (mem_univ i) (mem_univ a)).not
    ((h.germ_bijOn t).injOn.eq_iff (mem_univ i) (mem_univ b)).not

/-- A class at the first edge of a triple line avoiding the wing to a face lies in the class at
the node avoiding that face. -/
theorem IsReading.subset_corner (h : IsReading hT.spine.finite g η germ) {t : σ} {i a : Fin 4}
    (hia : i ≠ a) {m : Finset E} (hm : IsWingAt hT.spine.finite η germ t a i m)
    {U V : Set (Finset E)} (hU : IsClassAt K A {η t} U)
    (hUi : ∀ f ∈ linkEdges hT.spine.finite (η t),
      (Bounds U (insert (η t) f) ↔ germ t i ∉ arcEnds (linkEdges hT.spine.finite (η t)) f))
    (hV : IsClassAt K A {η t, germ t a} V)
    (hVm : ∀ τ ∈ trianglesAt hT.spine.finite {η t, germ t a}, Bounds V τ ↔ τ ≠ m) : V ⊆ U := by
  have hsing := (h.isSingularEdge_germ hT t a).2
  obtain ⟨j, k, hja, hji, hka, hki, hjk⟩ :=
    (by decide : ∀ a i : Fin 4, i ≠ a → ∃ j k, j ≠ a ∧ j ≠ i ∧ k ≠ a ∧ k ≠ i ∧ j ≠ k) a i hia
  obtain ⟨τj, hτj⟩ := h.exists_isWingAt hT t hja.symm
  obtain ⟨τk, hτk⟩ := h.exists_isWingAt hT t hka.symm
  have hinj : ∀ {b b' τ}, IsWingAt hT.spine.finite η germ t a b τ →
      IsWingAt hT.spine.finite η germ t a b' τ → a ≠ b → b' = b := fun {b b' τ} h₁ h₂ hne ↦ by
    have hmem : germ t b ∈ ({germ t a, germ t b'} : Set E) := by
      rw [← h₂.2, h₁.2]; exact Or.inr rfl
    rcases hmem with he | he
    · exact absurd ((h.germ_bijOn t).injOn (mem_univ b) (mem_univ a) he).symm hne
    · exact ((h.germ_bijOn t).injOn (mem_univ b) (mem_univ b') he).symm
  have hjm : τj ≠ m := fun he ↦ hji (hinj hm (he ▸ hτj) hia.symm)
  have hkm : τk ≠ m := fun he ↦ hki (hinj hm (he ▸ hτk) hia.symm)
  have hne : τj ≠ τk := fun he ↦ hjk (hinj hτk (he ▸ hτj) hka.symm)
  obtain ⟨W, ⟨hW, hVW⟩, -⟩ := hV.existsUnique_superset
    (s := {η t}) (by simp)
  have up : ∀ {τ}, τ ∈ trianglesAt hT.spine.finite {η t, germ t a} → τ ≠ m → Bounds W τ :=
    fun {τ} hτ hne ↦ by
      obtain ⟨σ, hσ, hts⟩ := (hVm τ hτ).2 hne
      exact ⟨σ, hVW hσ, hts⟩
  rwa [eq_of_bounds_two hT hsing (by simp) hτj.1 hτk.1 hne hU hW
    ((h.bounds_iff hT hUi hτj).2 ⟨hia, hji.symm⟩) ((h.bounds_iff hT hUi hτk).2 ⟨hia, hki.symm⟩)
    (up hτj.1 hjm) (up hτk.1 hkm)]

/-- Wings at the start of a triple line are linked only when they are equal. -/
theorem IsReading.eq_of_wingLinked (h : IsReading hT.spine.finite g η germ) {t : σ} {a : Fin 4}
    {τ τ' : Finset E}
    (hτ : WingLinked hT.spine.finite ({η t, germ t a}, τ) ({η t, germ t a}, τ')) : τ = τ' := by
  rcases Relation.ReflTransGen.cases_head hτ with he | ⟨p, hs, -⟩
  · exact congrArg Prod.snd he
  obtain ⟨k, v, hv, h0, h1⟩ := exists_tripleLine hT.spine (h.node_bijOn.mapsTo (mem_univ t))
    (h.isSingularEdge_germ hT t a).2
  rw [← h0, ← h1] at hs hτ
  exact hv.eq_of_linked hT.spine hs.1.2.2.2 .refl hτ

/-- **A gluing read from a thickened special polyhedron has no reversed edge.** -/
theorem IsReading.hasNoReversedEdge [FiniteDimensional ℝ E]
    (h : IsReading hT.spine.finite g η germ) (hfull : IsFullSingular hT.spine.finite)
    (hspec : IsSpecialPolyhedron (restrict K A).space)
    (hsing : Subtype.val '' spineSingularSet (restrict K A).space = singularSet hT.spine.finite) :
    g.HasNoReversedEdge := by
  classical
  obtain ⟨name, hbij, hname⟩ := hT.exists_names hfull hspec hsing
  have hcorner : ∀ t i, ∃ U, IsClassAt K A {η t} U ∧
      ∀ f ∈ linkEdges hT.spine.finite (η t), (Bounds U (insert (η t) f) ↔
        germ t i ∉ arcEnds (linkEdges hT.spine.finite (η t)) f) := fun t i ↦
    ((hT.vertex_four _ (h.link_four hT t).1 (h.link_four hT t).2).1 _
      (Finset.mem_coe.1 ((h.germ_bijOn t).mapsTo (mem_univ i)))).exists
  choose U hU hUi using hcorner
  -- the name of the side at the first end
  let Val : σ → Fin 4 → Fin 4 → Bool → Prop := fun t i j x ↦
    ∃ a b τ S, a ≠ b ∧ a ≠ i ∧ a ≠ j ∧ b ≠ i ∧ b ≠ j ∧
      IsWingAt hT.spine.finite η germ t a b τ ∧ IsClassAt K A τ S ∧ S ⊆ U t i ∧ name τ S = x
  have hside : ∀ {t} {i a b : Fin 4} {τ}, IsWingAt hT.spine.finite η germ t a b τ →
      i ≠ a → i ≠ b → ∃ S, IsClassAt K A τ S ∧ S ⊆ U t i := fun {t i a b τ} hτ hia hib ↦
    (bounds_iff_exists_subset (hU t i)
      (Finset.singleton_subset_iff.2 (((mem_trianglesAt _).1 hτ.1).2 (by simp)))).1
      ((h.bounds_iff hT (hUi t i) hτ).2 ⟨hia, hib⟩)
  have hex : ∀ t i j, i ≠ j → ∃ x, Val t i j x := fun t i j hij ↦ by
    obtain ⟨a, b, hab, hai, haj, hbi, hbj⟩ := (by decide : ∀ i j : Fin 4, i ≠ j →
      ∃ a b, a ≠ b ∧ a ≠ i ∧ a ≠ j ∧ b ≠ i ∧ b ≠ j) i j hij
    obtain ⟨τ, hτ⟩ := h.exists_isWingAt hT t hab
    obtain ⟨S, hS, hSU⟩ := hside hτ hai.symm hbi.symm
    exact ⟨_, a, b, τ, S, hab, hai, haj, hbi, hbj, hτ, hS, hSU, rfl⟩
  have huniq : ∀ {t i j x y}, i ≠ j → Val t i j x → Val t i j y → x = y := by
    rintro t i j x y hij ⟨a, b, τ, S, hab, hai, haj, hbi, hbj, hτ, hS, hSU, rfl⟩
      ⟨a', b', τ', S', hab', hai', haj', hbi', hbj', hτ', hS', hS'U, rfl⟩
    have hsame : ({germ t a, germ t b} : Set E) = {germ t a', germ t b'} := by
      rcases (by decide : ∀ i j a b a' b' : Fin 4, i ≠ j → a ≠ b → a ≠ i → a ≠ j → b ≠ i →
          b ≠ j → a' ≠ b' → a' ≠ i → a' ≠ j → b' ≠ i → b' ≠ j →
          (a' = a ∧ b' = b) ∨ (a' = b ∧ b' = a))
        i j a b a' b' hij hab hai haj hbi hbj hab' hai' haj' hbi' hbj' with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact Set.pair_comm _ _
    have hq : η t ∈ τ := ((mem_trianglesAt _).1 hτ.1).2 (by simp)
    have hq' : η t ∈ τ' := ((mem_trianglesAt _).1 hτ'.1).2 (by simp)
    have hΓ := erase_mem_linkEdges_of_mem _ hτ.1 hq
    have key := hT.name_eq_of_linked hfull hname (h.link_four hT t).1 (hU t i) hΓ
      ((h.link_four hT t).2.linked_of_arcEnds_eq rfl hΓ (erase_mem_linkEdges_of_mem _ hτ'.1 hq')
        (hτ.2.trans (hsame.trans hτ'.2.symm))) (S := S) (S' := S')
    rw [Finset.insert_erase hq, Finset.insert_erase hq'] at key
    exact key hS hSU hS' hS'U
  -- reversal changes the name
  have hrev : ∀ {t i j x}, i ≠ j → Val t i j x → ¬ Val t j i x := by
    rintro t i j x hij ⟨a, b, τ, S, hab, hai, haj, hbi, hbj, hτ, hS, hSU, rfl⟩ hji
    obtain ⟨S', hS', hS'U⟩ := hside hτ haj.symm hbj.symm
    have hτL := ((mem_trianglesAt _).1 hτ.1).1
    have he := huniq hij.symm hji
      ⟨a, b, τ, S', hab, haj, hai, hbj, hbi, hτ, hS', hS'U, rfl⟩
    have hSS : S = S' := (hbij τ hτL.1 fun hsub ↦
      not_subset_of_card_three hT.spine hfull hτL.1 hτL.2 hsub).injOn hS hS' he
    subst hSS
    have hUU : U t i = U t j := by
      obtain ⟨σ', hσ⟩ := hS.nonempty
      exact (hU t i).eq_of_mem (hU t j) (hSU hσ) (hS'U hσ)
    obtain ⟨τ', hτ'⟩ := h.exists_isWingAt hT t (a := i) (b := a) hai.symm
    have := (h.bounds_iff hT (hUi t j) hτ').2 ⟨hij.symm, haj.symm⟩
    rw [← hUU] at this
    exact ((h.bounds_iff hT (hUi t i) hτ').1 this).1 rfl
  -- crossing a face keeps it
  have hglue : ∀ {t i j a x}, i ≠ j → a ≠ i → a ≠ j → Val t i j x →
      Val (g.partner (t, a)).1 (g.vertexMap (t, a) i) (g.vertexMap (t, a) j) x := by
    intro t i j a x hij hai haj hx
    obtain ⟨b, hab, hbi, hbj⟩ := (by decide : ∀ a i j : Fin 4, ∃ b, a ≠ b ∧ b ≠ i ∧ b ≠ j) a i j
    obtain ⟨τ, hτ⟩ := h.exists_isWingAt hT t hab
    obtain ⟨m, hm⟩ := h.exists_isWingAt hT t hai
    obtain ⟨hat, hsing₀⟩ := h.isSingularEdge_germ hT t a
    have hmτ : m ≠ τ := fun he ↦ by
      have hmem : germ t i ∈ ({germ t a, germ t b} : Set E) := by
        rw [← hτ.2, ← he, hm.2]; exact Or.inr rfl
      rcases hmem with he | he
      · exact hai ((h.germ_bijOn t).injOn (mem_univ i) (mem_univ a) he).symm
      · exact hbi ((h.germ_bijOn t).injOn (mem_univ i) (mem_univ b) he).symm
    obtain ⟨V, ⟨hV, hVm⟩, -⟩ := existsUnique_avoiding hT hsing₀ hm.1
    obtain ⟨S, hS, hSV⟩ := (bounds_iff_exists_subset hV ((mem_trianglesAt _).1 hτ.1).2).1
      ((hVm τ hτ.1).2 hmτ.symm)
    have hVU := h.subset_corner hT hai.symm hm (hU t i) (hUi t i) hV hVm
    obtain rfl : x = name τ S := huniq hij hx
      ⟨a, b, τ, S, hab, hai, haj, hbi, hbj, hτ, hS, hSV.trans hVU, rfl⟩
    obtain ⟨τ', hτ', hττ'⟩ := h.wing t a b hab τ hτ
    obtain ⟨m', hm', hmm'⟩ := h.wing t a i hai m hm
    obtain ⟨m'', V', S', -, hml, -, hV', hV'm, hS', hS'V, hval⟩ :=
      hT.exists_carried_side hfull hname (m₀ := m) ⟨hsing₀.1, hsing₀.2.1, hsing₀.2.2, hm.1⟩ hmτ
        hV hVm hS hSV hττ'
    obtain rfl : m'' = m' := h.eq_of_wingLinked hT ((WingLinked.symm hml).trans hmm')
    set π := g.vertexMap (t, a)
    have hself : π a = (g.partner (t, a)).2 := g.vertexMap_self (t, a)
    have hne : ∀ {u w : Fin 4}, u ≠ w → π u ≠ π w := fun h ↦ π.injective.ne h
    have hVU' := h.subset_corner hT (hself ▸ hne hai.symm) hm' (hU _ (π i)) (hUi _ (π i)) hV' hV'm
    exact ⟨(g.partner (t, a)).2, π b, τ', S', hself ▸ hne hab, hself ▸ hne hai, hself ▸ hne haj,
      hne hbi, hne hbj, hτ', hS', hS'V.trans hVU', hval⟩
  let φ : σ × Fin 4 × Fin 4 → Bool → Prop := fun x b ↦ x.2.1 ≠ x.2.2 ∧ Val x.1 x.2.1 x.2.2 b
  have hinv : ∀ x y, g.PairGlued x y → φ x = φ y := by
    rintro ⟨t, i, j⟩ _ ⟨a, hai, haj, rfl⟩
    funext b
    simp only [φ, eq_iff_iff]
    constructor
    · exact fun ⟨hij, hv⟩ ↦ ⟨(g.vertexMap (t, a)).injective.ne hij, hglue hij hai haj hv⟩
    · intro ⟨hij', hv⟩
      have hij : i ≠ j := fun he ↦ hij' (congrArg _ he)
      obtain ⟨x, hx⟩ := hex t i j hij
      exact ⟨hij, huniq hij' (hglue hij hai haj hx) hv ▸ hx⟩
  intro t i j hij he
  obtain ⟨x, hx⟩ := hex t i j hij
  have heq : φ (t, i, j) = φ (t, j, i) := congrArg (Quot.lift φ hinv) he
  exact hrev hij hx ((congrFun heq x).mp ⟨hij, hx⟩).2

end Reading

end Canon.GluingSpines
