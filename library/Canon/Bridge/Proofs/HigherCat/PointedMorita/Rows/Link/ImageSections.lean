import Canon.Other.Proofs.Lemmas.HigherCategory.EquivalenceEdge
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.PathFamily
import Canon.Other.Proofs.HigherCategory.Morita.Space

/-!
# Sections in the image of a replete inclusion of diagrams

An inclusion of diagrams is replete when at every object a simplex at one end of a path of
equivalences is in the image as soon as the one at the other end is.  Then the inclusion reflects
equivalences and a family of sections over an interval is in the image as soon as one of its ends
is.

## Main results

* `Canon.IsRepleteInclusion`, `Canon.NerveSection.InImage`
* `Canon.IsRepleteInclusion.isEquivalenceEdge_of_app`
* `Canon.IsRepleteInclusion.inImage_family`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon

variable {I : Type} [SmallCategory I] {R F : I ⥤ SSet.{u}} (ι : R ⟶ F)

/-- A map of diagrams which is injective at every object and whose image there is closed under
paths of equivalences. -/
structure IsRepleteInclusion : Prop where
  /-- The map is injective at every object. -/
  injective : ∀ c m, Function.Injective ((ι.app c).app m)
  /-- The ends of a path of equivalences are in the image together. -/
  mem_iff : ∀ c m (s : SSet.PathSimplex (𝟙 (F.obj c)) m),
    s.start ∈ (SSet.Subcomplex.range (ι.app c)).obj m ↔
      (SSet.pathEnd (𝟙 (F.obj c))).app m s ∈ (SSet.Subcomplex.range (ι.app c)).obj m

namespace NerveSection

variable {X X' : SSet.{0}} {p : X ⟶ nerve I}

/-- A section in the image of a map of diagrams. -/
def InImage (s : NerveSection p F) : Prop :=
  ∃ s' : NerveSection p R, s'.push ι = s

variable {ι}

theorem InImage.pullback {s : NerveSection p F} (hs : s.InImage ι) (φ : X' ⟶ X) :
    (s.pullback φ).InImage ι := by
  obtain ⟨s', rfl⟩ := hs
  exact ⟨s'.pullback φ, rfl⟩

end NerveSection

variable {ι}

namespace IsRepleteInclusion

variable (hι : IsRepleteInclusion ι) {X : SSet.{0}} {p : X ⟶ nerve I}

include hι

theorem push_injective :
    Function.Injective (fun s : NerveSection p R ↦ s.push ι) := fun _ _ h ↦
  NerveSection.ext (funext fun m ↦ funext fun x ↦
    hι.injective _ m (congrArg (fun s : NerveSection p F ↦ s.app x) h))

/-- A section is in the image when all its values are. -/
theorem inImage_iff (s : NerveSection p F) : s.InImage ι ↔
    ∀ m (x : X.obj m), s.app x ∈ (SSet.Subcomplex.range (ι.app _)).obj m := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨s', rfl⟩ m x
    exact ⟨s'.app x, rfl⟩
  · choose a ha using h
    refine ⟨⟨fun {m} x ↦ a m x, fun {m m'} g x ↦ hι.injective _ m' ?_⟩,
      NerveSection.ext (funext fun m ↦ funext fun x ↦ ha m x)⟩
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (ι.naturality _) m') _).trans ?_
    show (F.map _).app m' ((ι.app _).app m' (a m' (X.map g x))) = _
    rw [ha, NatTrans.naturality_apply (ι.app _) g, ha]
    exact s.compat g x

/-- A simplex whose edges from the first vertex are equivalences is in the image with that
vertex. -/
theorem mem_range_of_edges {c : I} {m : SimplexCategory} (σ : (F.obj c).obj (op m))
    (h₀ : (F.obj c).map (SimplexCategory.const ⦋0⦌ m 0).op σ ∈
      (SSet.Subcomplex.range (ι.app c)).obj (op ⦋0⦌))
    (hσ : ∀ i, SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((F.obj c).map
      (SimplexCategory.mkOfLe (0 : Fin (m.len + 1)) i (Fin.zero_le i)).op σ))) :
    σ ∈ (SSet.Subcomplex.range (ι.app c)).obj (op m) := by
  let μ : SSet.stdSimplex.{u}.obj m ⊗ (Δ[1] : SSet.{u}) ⟶ SSet.stdSimplex.obj m :=
    { app := fun k ↦ ↾fun z ↦ SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
        ⟨fun t ↦ if (SSet.stdSimplex.objEquiv z.2).toOrderHom t = 0 then 0
          else (SSet.stdSimplex.objEquiv z.1).toOrderHom t, fun t t' h ↦ by
          have h' := (SSet.stdSimplex.objEquiv z.2).toOrderHom.monotone h
          dsimp only
          split_ifs with h₁ h₂
          · exact le_rfl
          · exact Fin.zero_le _
          · next h₂ => exact absurd (le_antisymm (h'.trans h₂.le) (Fin.zero_le _)) h₁
          · exact (SSet.stdSimplex.objEquiv z.1).toOrderHom.monotone h⟩)
      naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl }
  let start : (F.obj c).obj (op m) := (F.obj c).map (SimplexCategory.const m m 0).op σ
  have hz : SSet.ι₀ ≫ μ = SSet.stdSimplex.map (SimplexCategory.const m m 0) := by
    refine SSet.hom_ext fun k ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    exact SSet.stdSimplex.objEquiv.injective
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ rfl)))
  have ho : SSet.ι₁ ≫ μ = 𝟙 _ := by
    refine SSet.hom_ext fun k ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    exact SSet.stdSimplex.objEquiv.injective
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ rfl)))
  let P : SSet.PathSimplex (𝟙 (F.obj c)) (op m) :=
    { start := start
      path := μ ≫ SSet.yonedaEquiv.symm σ
      path_zero := by
        rw [reassoc_of% hz, Category.comp_id]
        exact SSet.yonedaEquiv_symm_naturality_left _ σ
      invertible := fun x ↦ by
        refine SSet.isEquivalenceEdge_of_edge_eq ?_
          (hσ ((SSet.stdSimplex.objEquiv x).toOrderHom 0))
        refine ((SSet.yonedaEquiv_symm_app_objEquiv_symm σ _).trans ?_).symm
        refine congrArg (fun θ : ⦋1⦌ ⟶ m ↦ (F.obj c).map θ.op σ) ?_
        refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun t ↦ ?_))
        fin_cases t <;> rfl }
  have hend : (SSet.pathEnd (𝟙 (F.obj c))).app _ P = σ := by
    show SSet.yonedaEquiv (SSet.ι₁ ≫ μ ≫ SSet.yonedaEquiv.symm σ) = σ
    rw [reassoc_of% ho, Equiv.apply_symm_apply]
  rw [← hend, ← hι.mem_iff c _ P]
  obtain ⟨v, hv⟩ := h₀
  refine ⟨(R.obj c).map (SimplexCategory.const m ⦋0⦌ 0).op v, ?_⟩
  rw [NatTrans.naturality_apply (ι.app c), hv, ← Functor.map_comp_apply, ← op_comp]
  exact congrArg (fun θ : m ⟶ m ↦ (F.obj c).map θ.op σ)
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl))

/-- An equivalence starting in the image is in it. -/
theorem mem_range_of_equivalence {c : I} {x y : (F.obj c) _⦋0⦌} (e : SSet.Edge x y)
    (he : SSet.IsEquivalenceEdge_o e) (hx : x ∈ (SSet.Subcomplex.range (ι.app c)).obj (op ⦋0⦌)) :
    e.edge ∈ (SSet.Subcomplex.range (ι.app c)).obj (op ⦋1⦌) := by
  refine hι.mem_range_of_edges e.edge ?_ fun i ↦ ?_
  · rw [show SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1 from by decide]
    exact Set.mem_of_eq_of_mem e.src_eq hx
  · fin_cases i
    · refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.id x) ?_
        ⟨SSet.Edge.InvStruct.invStructId x⟩
      refine ((SSet.Edge.id_edge x).trans (congrArg ((F.obj c).σ 0) e.src_eq.symm)).trans ?_
      exact ((F.obj c).map_comp_apply _ _ _).symm.trans
        (congrArg (fun θ : ⦋1⦌ ⟶ ⦋1⦌ ↦ (F.obj c).map θ.op e.edge) (by decide))
    · exact SSet.isEquivalenceEdge_of_edge_eq (e := e)
        ((congrArg (fun θ : ⦋1⦌ ⟶ ⦋1⦌ ↦ (F.obj c).map θ.op e.edge)
          (show SimplexCategory.mkOfLe (0 : Fin 2) 1 (Fin.zero_le 1) = 𝟙 _ by decide)).trans
            ((F.obj c).map_id_apply _ _)).symm he

/-- A replete inclusion reflects equivalences. -/
theorem isEquivalenceEdge_of_app {c : I} {e : (R.obj c) _⦋1⦌}
    (he : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((ι.app c).app _ e))) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' e) := by
  obtain ⟨J⟩ := he
  let J' : J.inv.InvStruct :=
    { inv := SSet.Edge.mk' ((ι.app c).app _ e), homInvId := J.invHomId, invHomId := J.homInvId }
  have hy : (F.obj c).δ 0 ((ι.app c).app _ e) ∈
      (SSet.Subcomplex.range (ι.app c)).obj (op ⦋0⦌) :=
    ⟨(R.obj c).δ 0 e, SSet.δ_naturality_apply _ 0 e⟩
  obtain ⟨g, hg⟩ := hι.mem_range_of_equivalence J.inv ⟨J'⟩ hy
  have hδ : ∀ {d : ℕ} (i : Fin (d + 2)) (a : (R.obj c) _⦋d + 1⦌),
      (ι.app c).app _ ((R.obj c).δ i a) = (F.obj c).δ i ((ι.app c).app _ a) :=
    fun i a ↦ SSet.δ_naturality_apply _ i a
  have g₁ : (R.obj c).δ 1 g = (R.obj c).δ 0 e := hι.injective _ _ <| by
    rw [hδ, hδ, hg]
    exact J.inv.src_eq
  have g₀ : (R.obj c).δ 0 g = (R.obj c).δ 1 e := hι.injective _ _ <| by
    rw [hδ, hδ, hg]
    exact J.inv.tgt_eq
  let g' : SSet.Edge ((R.obj c).δ 0 e) ((R.obj c).δ 1 e) := SSet.Edge.mk g g₁ g₀
  have htri : ∀ {a b : (R.obj c) _⦋0⦌} (u : SSet.Edge a b) (v : SSet.Edge b a)
      {a' b' : (F.obj c) _⦋0⦌} {u' : SSet.Edge a' b'} {v' : SSet.Edge b' a'}
      (_ : (ι.app c).app _ u.edge = u'.edge) (_ : (ι.app c).app _ v.edge = v'.edge)
      (_ : SSet.IsEquivalenceEdge_o u') (_ : (ι.app c).app _ a = a')
      (_ : SSet.Edge.CompStruct u' v' (SSet.Edge.id a')),
      Nonempty (SSet.Edge.CompStruct u v (SSet.Edge.id a)) := by
    intro a b u v a' b' u' v' hu hv heq ha C
    obtain ⟨T, hT⟩ := hι.mem_range_of_edges (m := ⦋2⦌) C.simplex ⟨a, by
      refine ha.trans ((u'.src_eq.symm.trans (congrArg ((F.obj c).δ 1) C.d₂.symm)).trans ?_)
      exact ((F.obj c).map_comp_apply _ _ _).symm.trans
        (congrArg (fun θ : ⦋0⦌ ⟶ ⦋2⦌ ↦ (F.obj c).map θ.op C.simplex) (by decide))⟩ fun i ↦ by
      fin_cases i
      · refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.id a') ?_
          ⟨SSet.Edge.InvStruct.invStructId a'⟩
        refine ((SSet.Edge.id_edge a').trans
          (congrArg ((F.obj c).σ 0) (u'.src_eq.symm.trans
            (congrArg ((F.obj c).δ 1) C.d₂.symm)))).trans ?_
        refine (((F.obj c).map_comp_apply _ _ _).symm.trans
          ((F.obj c).map_comp_apply _ _ _).symm).trans ?_
        exact congrArg (fun θ : ⦋1⦌ ⟶ ⦋2⦌ ↦ (F.obj c).map θ.op C.simplex) (by decide)
      · exact SSet.isEquivalenceEdge_of_edge_eq (e := u') (C.d₂.symm.trans
          (congrArg (fun θ : ⦋1⦌ ⟶ ⦋2⦌ ↦ (F.obj c).map θ.op C.simplex) (by decide))) heq
      · exact SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.id a') (C.d₁.symm.trans
          (congrArg (fun θ : ⦋1⦌ ⟶ ⦋2⦌ ↦ (F.obj c).map θ.op C.simplex) (by decide)))
          ⟨SSet.Edge.InvStruct.invStructId a'⟩
    refine ⟨SSet.Edge.CompStruct.mk T ?_ ?_ ?_⟩ <;> refine hι.injective _ _ ?_ <;> rw [hδ, hT]
    · rw [hu]; exact C.d₂
    · rw [hv]; exact C.d₀
    · rw [SSet.Edge.id_edge, SSet.σ_naturality_apply, ha, ← SSet.Edge.id_edge]; exact C.d₁
  obtain ⟨C₁⟩ := htri (SSet.Edge.mk' e) g' rfl hg ⟨J⟩ (hδ 1 e) J.homInvId
  obtain ⟨C₂⟩ := htri g' (SSet.Edge.mk' e) hg rfl ⟨J'⟩ (hδ 0 e) J.invHomId
  exact ⟨⟨g', C₁, C₂⟩⟩

/-- A section of the diagram of invertible paths has its ends in the image together. -/
theorem inImage_pathSection (s : NerveSection p (SSet.pathDiagram (𝟙 F))) :
    (s.push (SSet.pathDiagramStart (𝟙 F))).InImage ι ↔
      (s.push (SSet.pathDiagramEnd (𝟙 F))).InImage ι := by
  rw [hι.inImage_iff, hι.inImage_iff]
  exact forall_congr' fun m ↦ forall_congr' fun x ↦ hι.mem_iff _ m (s.app x)

/-- The ends of an invertible family over an interval are in the image together. -/
theorem inImage_atParam_iff (t : NerveSection (fst X (Δ[1] : SSet.{0}) ≫ p) F)
    (ht : ∀ e : (X ⊗ (Δ[1] : SSet.{0})) _⦋1⦌,
      (∃ a, e.1 = X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a) →
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (t.app e)))
    (r r' : (Δ[1] : SSet.{0}) _⦋0⦌) :
    (t.atParam r).InImage ι ↔ (t.atParam r').InImage ι := by
  obtain ⟨s, h₀, h₁⟩ := NerveSection.exists_pathSection t ht
  have h : ∀ r, (t.atParam r).InImage ι ↔ (s.push (SSet.pathDiagramEnd (𝟙 F))).InImage ι := by
    intro r
    obtain ⟨r, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective r
    fin_cases r
    · exact (iff_of_eq (congrArg (NerveSection.InImage ι) h₀.symm)).trans
        (hι.inImage_pathSection s)
    · exact iff_of_eq (congrArg (NerveSection.InImage ι) h₁.symm)
  exact (h r).trans (h r').symm

/-- An invertible family over an interval is in the image with one of its ends. -/
theorem inImage_family (t : NerveSection (fst X (Δ[1] : SSet.{0}) ≫ p) F)
    (ht : ∀ e : (X ⊗ (Δ[1] : SSet.{0})) _⦋1⦌,
      (∃ a, e.1 = X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a) →
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (t.app e)))
    {r : (Δ[1] : SSet.{0}) _⦋0⦌} (hr : (t.atParam r).InImage ι) : t.InImage ι := by
  let M : (Δ[1] : SSet.{0}) ⊗ (Δ[1] : SSet.{0}) ⟶ Δ[1] :=
    { app := fun k ↦ ↾fun z ↦ SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
        ⟨fun t ↦ max ((SSet.stdSimplex.objEquiv z.1).toOrderHom t)
          ((SSet.stdSimplex.objEquiv z.2).toOrderHom t), fun _ _ h ↦
          max_le_max ((SSet.stdSimplex.objEquiv z.1).toOrderHom.monotone h)
            ((SSet.stdSimplex.objEquiv z.2).toOrderHom.monotone h)⟩)
      naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl }
  let α : (X ⊗ (Δ[1] : SSet.{0})) ⊗ (Δ[1] : SSet.{0}) ⟶ X ⊗ (Δ[1] : SSet.{0}) :=
    lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ M)
  let U : NerveSection (fst (X ⊗ (Δ[1] : SSet.{0})) (Δ[1] : SSet.{0}) ≫
      fst X (Δ[1] : SSet.{0}) ≫ p) F := t.pullback α
  have hU : ∀ e : ((X ⊗ (Δ[1] : SSet.{0})) ⊗ (Δ[1] : SSet.{0})) _⦋1⦌,
      (∃ a, e.1 = (X ⊗ (Δ[1] : SSet.{0})).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a) →
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (U.app e)) :=
    fun e ⟨a, ha⟩ ↦ ht (α.app _ e) ⟨a.1, congrArg Prod.fst ha⟩
  let r₁ : (Δ[1] : SSet.{0}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 1
  let r₀ : (Δ[1] : SSet.{0}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
  have h₁ : U.atParam r₁ = (t.atParam r₁).pullback (fst X (Δ[1] : SSet.{0})) :=
    NerveSection.ext (funext fun m ↦ funext fun x ↦ eq_of_heq (NerveSection.app_heq t
      (Prod.ext rfl (SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
        (OrderHom.ext _ _ (funext fun _ ↦ max_eq_right (Fin.le_last _))))))))
  have h₀ : U.atParam r₀ = t :=
    NerveSection.ext (funext fun m ↦ funext fun x ↦ eq_of_heq (NerveSection.app_heq t
      (Prod.ext rfl (SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
        (OrderHom.ext _ _ (funext fun _ ↦ max_eq_left (Fin.zero_le _))))))))
  exact h₀ ▸ (hι.inImage_atParam_iff U hU r₁ r₀).1
    (h₁ ▸ ((hι.inImage_atParam_iff t ht r r₁).1 hr).pullback _)

end IsRepleteInclusion

end Canon
