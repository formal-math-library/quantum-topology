/-
The categories of decorated complexes and of decorated manifolds with smooth strata.
-/
import Canon.DefectTQFT.Bord.Category
import Canon.Lemmas.CategoryTheory.Matching
import Canon.Lemmas.DefectTQFT.Bord.Absorb
import Canon.Lemmas.DefectTQFT.SmoothBord.Category
import Canon.Lemmas.DefectTQFT.SmoothBord.DisjointUnion

/-!
# Triangulations match the two categories of decorated bordisms

The relation that a bordism of decorated complexes triangulates a decorated bordism with smooth
strata is compatible with gluing, cylinders, disjoint unions and the structure maps.  So when every
class of bordisms of one kind is matched with exactly one of the other, the symmetric monoidal
categories `DefectObj D` and `DecoratedClosed F` are equivalent.

## Main definitions

* `DefectTQFT.Triangulation M X`: the triangulations of a decorated manifold by a complex.
* `DefectTQFT.Triangulates a b f g`: the relation between classes of bordisms.
* `DefectTQFT.triangulationMarking D F`: the marking of decorated manifolds by complexes.
* `DefectTQFT.TriangulationsMatch D F`: triangulations exist and are unique.

## Main results

* `DefectTQFT.TriangulationsMatch.exists_equivalence`: the equivalence of categories.
-/

noncomputable section

universe u

namespace DefectTQFT

open OrientedStratified StratifiedComplex CategoryTheory MonoidalCategory

namespace DefectObj

variable {n m : ℕ} {D : DefectData.{u} n} {M M' M'' : DefectObj D}
  {X X' X'' : LabelledClosed.{0} (Σ i, D.Label i) m}

/-- The realisation of a disjoint union is that of the two summands. -/
def tensorSpace (M M' : DefectObj D) :
    (M.tensor M').complex.Space ≃ₜ M.complex.Space ⊕ M'.complex.Space :=
  (exists_tensorSpace M M').choose

/-- The triangulation of a disjoint union. -/
abbrev tensorMark (a : M.complex.Space ≃ₜ X.carrier) (a' : M'.complex.Space ≃ₜ X'.carrier) :
    (M.tensor M').complex.Space ≃ₜ (X.sum X').carrier :=
  (tensorSpace M M').trans (a.sumCongr a')

theorem tensorMark_symm_inl (a : M.complex.Space ≃ₜ X.carrier)
    (a' : M'.complex.Space ≃ₜ X'.carrier) (x : X.carrier) :
    ((tensorMark a a').symm (.inl x)).1 = markPoint (2 * ·) M.complex.vertexFinset (a.symm x).1 :=
  (exists_tensorSpace M M').choose_spec.1 _

theorem tensorMark_symm_inr (a : M.complex.Space ≃ₜ X.carrier)
    (a' : M'.complex.Space ≃ₜ X'.carrier) (x : X'.carrier) :
    ((tensorMark a a').symm (.inr x)).1 =
      markPoint (2 * · + 1) M'.complex.vertexFinset (a'.symm x).1 :=
  (exists_tensorSpace M M').choose_spec.2 _

theorem markPoint_tensorMark_inl (a : M.complex.Space ≃ₜ X.carrier)
    (a' : M'.complex.Space ≃ₜ X'.carrier) (f : ℕ → ℕ) (x : X.carrier) :
    markPoint f (M.tensor M').complex.vertexFinset ((tensorMark a a').symm (.inl x)).1 =
      markPoint (fun v => f (2 * v)) M.complex.vertexFinset (a.symm x).1 := by
  rw [tensorMark_symm_inl, markPoint_markPoint fun v hv _ => two_mul_mem_vertexFinset_tensor hv]
  rfl

theorem markPoint_tensorMark_inr (a : M.complex.Space ≃ₜ X.carrier)
    (a' : M'.complex.Space ≃ₜ X'.carrier) (f : ℕ → ℕ) (x : X'.carrier) :
    markPoint f (M.tensor M').complex.vertexFinset ((tensorMark a a').symm (.inr x)).1 =
      markPoint (fun v => f (2 * v + 1)) M'.complex.vertexFinset (a'.symm x).1 := by
  rw [tensorMark_symm_inr,
    markPoint_markPoint fun v hv _ => two_mul_add_one_mem_vertexFinset_tensor hv]
  rfl

end DefectObj

variable {n : ℕ} {D : DefectData.{u} (n + 1)} {F : (adjacencyLevel.{u} (n + 1)).Maps D.Label}
  {M N P M' N' M'' : DefectObj D} {X Y Z X' Y' X'' : DecoratedClosed F}

/-- An equivalent bordism is triangulated by the same complex. -/
theorem Prebordism.IsTriangulation.of_equiv {n m : ℕ} {D : DefectData.{u} n} {M N : DefectObj D}
    {X Y : LabelledClosed.{0} (Σ i, D.Label i) m} {W : Prebordism M N} {B B' : LabelledBord X Y}
    {a : M.complex.Space ≃ₜ X.carrier} {b : N.complex.Space ≃ₜ Y.carrier}
    {h : W.complex.Space ≃ₜ B.carrier} (hW : W.IsTriangulation B a b h) (e : B.Equiv B') :
    ∃ k, W.IsTriangulation B' a b k := by
  obtain ⟨g, ⟨hg, δ, hδ, hin, hout⟩, hl⟩ := e
  refine ⟨h.trans g, ⟨fun x => (hW.labelAt_eq x).trans (congrArg some (hl _).symm),
    fun hs hT x hx => (hW.hasTopCoordinates hs hT hx).map_isIsoAt (hg _)
      (Filter.Eventually.of_forall fun y => ?_)⟩, fun x => ?_, fun x => ?_⟩
  · show simplexCoords hs (h.symm (g.symm (g y))).1 = _
    rw [g.symm_apply_apply]
  · rw [← hin _ hδ]
    show (h.symm (g.symm (g _))).1 = _
    rw [g.symm_apply_apply, hW.symm_in]
  · rw [← hout _ hδ]
    show (h.symm (g.symm (g _))).1 = _
    rw [g.symm_apply_apply, hW.symm_out]

instance : IsEmpty (DefectObj.empty D).complex.Space :=
  ⟨fun x => by simpa [StratifiedComplex.faces, DefectObj.empty, StratifiedComplex.empty] using
    x.2.2.2.1⟩

/-- The triangulations of the decorated manifold `X` by the complex `M`. -/
def Triangulation (M : DefectObj D) (X : DecoratedClosed F) : Type :=
  {a : M.complex.Space ≃ₜ X.carrier // IsLabelledTriangulation M.complex X.strat X.label a}

namespace Triangulation

/-- The empty complex triangulates the empty manifold. -/
def empty (D : DefectData.{u} (n + 1)) (F : (adjacencyLevel.{u} (n + 1)).Maps D.Label) :
    Triangulation (DefectObj.empty D) (DecoratedClosed.empty F) :=
  ⟨Homeomorph.empty, fun x => isEmptyElim x, fun _ _ x _ => isEmptyElim x⟩

/-- The triangulation of a disjoint union. -/
def tensor (a : Triangulation M X) (a' : Triangulation M' X') :
    Triangulation (M.tensor M') (X.sum X') :=
  ⟨DefectObj.tensorMark a.1 a'.1, DefectObj.isLabelledTriangulation_tensor
    (DefectObj.exists_tensorSpace M M').choose_spec.1
    (DefectObj.exists_tensorSpace M M').choose_spec.2 X.mem_stratum X'.mem_stratum a.2 a'.2⟩

end Triangulation

/-- For triangulated ends, the class `f` of bordisms of complexes contains one that triangulates a
bordism in the class `g`. -/
def Triangulates (a : Triangulation M X) (b : Triangulation N Y) (f : M ⟶ N) (g : X ⟶ Y) : Prop :=
  ∃ (W : DefectBordism M N) (B : DecoratedBord X Y) (h : _), W.toHom = f ∧ B.toHom = g ∧
    W.toPrebordism.IsTriangulation B.toLabelledBord a.1 b.1 h

namespace Triangulates

theorem id (a : Triangulation M X) : Triangulates a a (𝟙 M) (𝟙 X) :=
  have ⟨h, hh⟩ := Prebordism.exists_isTriangulation_cylinder a.2
  ⟨.cylinder M, .cylinder X, h, rfl, rfl, hh⟩

theorem comp {a : Triangulation M X} {b : Triangulation N Y} {c : Triangulation P Z} {f : M ⟶ N}
    {f' : N ⟶ P} {g : X ⟶ Y} {g' : Y ⟶ Z} (h : Triangulates a b f g)
    (h' : Triangulates b c f' g') : Triangulates a c (f ≫ f') (g ≫ g') := by
  obtain ⟨W, B, k, rfl, rfl, hk⟩ := h
  obtain ⟨V, C, l, rfl, rfl, hl⟩ := h'
  obtain ⟨m, hm⟩ := hk.comp W.hasEnds V.hasEnds B.mem_stratum C.mem_stratum
    (DecoratedBord.cylinder Y).mem_stratum b.2 hl
  refine ⟨W.comp V, (B.comp (.cylinder Y)).comp C, m, rfl, ?_, hm⟩
  exact congrArg (· ≫ C.toHom) (Category.comp_id B.toHom)

theorem tensor {a : Triangulation M X} {b : Triangulation N Y} {a' : Triangulation M' X'}
    {b' : Triangulation N' Y'} {f : M ⟶ N} {g : X ⟶ Y} {f' : M' ⟶ N'} {g' : X' ⟶ Y'}
    (h : Triangulates a b f g) (h' : Triangulates a' b' f' g') :
    Triangulates (a.tensor a') (b.tensor b') (f ⊗ₘ f') (g ⊗ₘ g') := by
  obtain ⟨W, B, k, rfl, rfl, hk⟩ := h
  obtain ⟨V, C, l, rfl, rfl, hl⟩ := h'
  obtain ⟨m, hm⟩ := hk.tensor W.hasEnds V.hasEnds B.mem_stratum C.mem_stratum
    (DefectObj.exists_tensorSpace M M').choose_spec.1
    (DefectObj.exists_tensorSpace M M').choose_spec.2
    (DefectObj.exists_tensorSpace N N').choose_spec.1
    (DefectObj.exists_tensorSpace N N').choose_spec.2 hl
  exact ⟨W.tensor V, B.sum C, m, rfl, rfl, hm⟩

/-- A renaming of the vertices triangulates an isomorphism when it does so on points. -/
theorem renameHom (a : Triangulation M X) (b : Triangulation N Y) {f : ℕ → ℕ}
    (hf : Set.InjOn f M.complex.vertices) (hN : N.complex = M.complex.map f)
    {e : X.carrier ≃ₜ Y.carrier} (he : DecoratedClosed.IsIso X Y e)
    (h : ∀ x, markPoint f M.complex.vertexFinset (a.1.symm x).1 = (b.1.symm (e x)).1) :
    Triangulates a b (DefectObj.renameHom f hf hN) (DecoratedClosed.homeoHom e he) :=
  have ⟨k, hk⟩ := Prebordism.exists_isTriangulation_renumber (b := b.1) a.2 hf hN he fun x => by
    rw [← h, Homeomorph.symm_apply_apply]
  ⟨.renumber f hf hN, .ofHomeo e he, k, rfl, rfl, hk⟩

theorem associator (a : Triangulation M X) (a' : Triangulation M' X')
    (a'' : Triangulation M'' X'') : Triangulates ((a.tensor a').tensor a'')
      (a.tensor (a'.tensor a'')) (α_ M M' M'').hom (α_ X X' X'').hom := by
  refine renameHom _ _ injective_assocRename.injOn (DefectObj.complex_assoc M M' M'')
    (DecoratedClosed.isIso_assocHomeo X X' X'') ?_
  rintro ((x | x) | x)
  · refine (DefectObj.markPoint_tensorMark_inl _ _ _ _).trans
      ((DefectObj.markPoint_tensorMark_inl _ _ _ _).trans ?_)
    refine Eq.trans ?_ (DefectObj.tensorMark_symm_inl _ _ _).symm
    exact markPoint_congr (fun v _ => by simp) _
  · refine (DefectObj.markPoint_tensorMark_inl _ _ _ _).trans
      ((DefectObj.markPoint_tensorMark_inr _ _ _ _).trans ?_)
    refine Eq.trans ?_ ((DefectObj.tensorMark_symm_inr _ _ _).trans
      (DefectObj.markPoint_tensorMark_inl _ _ _ _)).symm
    exact markPoint_congr (fun v _ => by simp) _
  · refine (DefectObj.markPoint_tensorMark_inr _ _ _ _).trans ?_
    refine Eq.trans ?_ ((DefectObj.tensorMark_symm_inr _ _ _).trans
      (DefectObj.markPoint_tensorMark_inr _ _ _ _)).symm
    exact markPoint_congr (fun v _ => by simp) _

theorem leftUnitor (a : Triangulation M X) : Triangulates ((Triangulation.empty D F).tensor a) a
    (λ_ M).hom (λ_ X).hom := by
  refine renameHom _ _ (DefectObj.injOn_half_emptyTensor M) (DefectObj.complex_half_emptyTensor M)
    (DecoratedClosed.isIso_emptySumHomeo X) ?_
  rintro (x | x)
  · exact isEmptyElim x
  · refine (DefectObj.markPoint_tensorMark_inr _ _ _ _).trans ?_
    refine (markPoint_congr (fun v _ => ?_) _).trans (markPoint_id_space _)
    show (2 * v + 1) / 2 = v
    omega

theorem rightUnitor (a : Triangulation M X) : Triangulates (a.tensor (Triangulation.empty D F)) a
    (ρ_ M).hom (ρ_ X).hom := by
  refine renameHom _ _ (DefectObj.injOn_half_tensorEmpty M) (DefectObj.complex_half_tensorEmpty M)
    (DecoratedClosed.isIso_sumEmptyHomeo X) ?_
  rintro (x | x)
  · refine (DefectObj.markPoint_tensorMark_inl _ _ _ _).trans ?_
    refine (markPoint_congr (fun v _ => ?_) _).trans (markPoint_id_space _)
    show 2 * v / 2 = v
    omega
  · exact isEmptyElim x

theorem braiding (a : Triangulation M X) (a' : Triangulation M' X') :
    Triangulates (a.tensor a') (a'.tensor a) (β_ M M').hom (β_ X X').hom := by
  refine renameHom _ _ injective_swapRename.injOn (DefectObj.complex_swap M M')
    (DecoratedClosed.isIso_swapHomeo X X') ?_
  rintro (x | x)
  · refine (DefectObj.markPoint_tensorMark_inl _ _ _ _).trans ?_
    refine Eq.trans ?_ (DefectObj.tensorMark_symm_inr _ _ _).symm
    exact markPoint_congr (fun v _ => by simp) _
  · refine (DefectObj.markPoint_tensorMark_inr _ _ _ _).trans ?_
    refine Eq.trans ?_ (DefectObj.tensorMark_symm_inl _ _ _).symm
    exact markPoint_congr (fun v _ => by simp) _

end Triangulates

variable (D F) in
/-- Triangulations mark decorated manifolds with smooth strata by decorated complexes. -/
def triangulationMarking : Marking.{0} (DefectObj D) (DecoratedClosed F) where
  Mark := Triangulation
  Rel := Triangulates
  id := Triangulates.id
  comp := Triangulates.comp
  unit := Triangulation.empty D F
  tensor := Triangulation.tensor
  tensorHom := Triangulates.tensor
  associator := Triangulates.associator
  leftUnitor := Triangulates.leftUnitor
  rightUnitor := Triangulates.rightUnitor
  braiding := Triangulates.braiding

/-- What triangulations have to do to make the two categories of decorated bordisms equivalent:
every decorated manifold has a triangulation and every complex triangulates one, also for bordisms
with given triangulated ends, and each class of bordisms determines the other. -/
structure TriangulationsMatch (D : DefectData.{u} (n + 1))
    (F : (adjacencyLevel.{u} (n + 1)).Maps D.Label) : Prop where
  exists_decoratedClosed : ∀ M : DefectObj D, ∃ X : DecoratedClosed F, Nonempty (Triangulation M X)
  exists_defectObj : ∀ X : DecoratedClosed F, ∃ M : DefectObj D, Nonempty (Triangulation M X)
  exists_decoratedBord : ∀ {M N : DefectObj D} {X Y : DecoratedClosed F} (a : Triangulation M X)
    (b : Triangulation N Y) (W : DefectBordism M N), ∃ (B : DecoratedBord X Y) (h : _),
      W.toPrebordism.IsTriangulation B.toLabelledBord a.1 b.1 h
  exists_defectBordism : ∀ {M N : DefectObj D} {X Y : DecoratedClosed F} (a : Triangulation M X)
    (b : Triangulation N Y) (B : DecoratedBord X Y), ∃ (W : DefectBordism M N) (h : _),
      W.toPrebordism.IsTriangulation B.toLabelledBord a.1 b.1 h
  equiv : ∀ {M N : DefectObj D} {X Y : DecoratedClosed F} {a : Triangulation M X}
    {b : Triangulation N Y} {W : DefectBordism M N} {B B' : DecoratedBord X Y} {h h' : _},
      W.toPrebordism.IsTriangulation B.toLabelledBord a.1 b.1 h →
      W.toPrebordism.IsTriangulation B'.toLabelledBord a.1 b.1 h' →
        B.toLabelledBord.Equiv B'.toLabelledBord
  isoRelEnds : ∀ {M N : DefectObj D} {X Y : DecoratedClosed F} {a : Triangulation M X}
    {b : Triangulation N Y} {W W' : DefectBordism M N} {B : DecoratedBord X Y} {h h' : _},
      W.toPrebordism.IsTriangulation B.toLabelledBord a.1 b.1 h →
      W'.toPrebordism.IsTriangulation B.toLabelledBord a.1 b.1 h' →
        W.toPrebordism.IsoRelEnds W'.toPrebordism

namespace TriangulationsMatch

/-- Triangulations match the two categories. -/
def matching (H : TriangulationsMatch D F) : Matching.{0} (DefectObj D) (DecoratedClosed F) where
  toMarking := triangulationMarking D F
  exists_right := H.exists_decoratedClosed
  exists_left := H.exists_defectObj
  exists_hom_right a b f := by
    obtain ⟨W, rfl⟩ := DefectBordism.exists_toHom_eq f
    obtain ⟨B, h, hh⟩ := H.exists_decoratedBord a b W
    exact ⟨B.toHom, W, B, h, rfl, rfl, hh⟩
  exists_hom_left a b g := by
    obtain ⟨B, rfl⟩ := DecoratedBord.exists_toHom_eq g
    obtain ⟨W, h, hh⟩ := H.exists_defectBordism a b B
    exact ⟨W.toHom, W, B, h, rfl, rfl, hh⟩
  right_unique := by
    rintro M N X Y a b f g g' ⟨W, B, h, rfl, rfl, hh⟩ ⟨W', B', h', hW, rfl, hh'⟩
    obtain ⟨k, hk⟩ := hh'.of_isoRelEnds B'.mem_stratum
      (DefectBordism.equivalent_iff_isoRelEnds.1 (DefectBordism.toHom_eq_toHom_iff.1 hW))
    exact DecoratedBord.toHom_eq_toHom_iff.2 (H.equiv hh hk)
  left_unique := by
    rintro M N X Y a b f f' g ⟨W, B, h, rfl, rfl, hh⟩ ⟨W', B', h', rfl, hB, hh'⟩
    obtain ⟨k, hk⟩ := hh'.of_equiv (DecoratedBord.toHom_eq_toHom_iff.1 hB)
    exact DefectBordism.toHom_eq_toHom_iff.2
      (DefectBordism.equivalent_iff_isoRelEnds.2 (H.isoRelEnds hh hk))

/-- The category of decorated complexes is equivalent to that of decorated manifolds with smooth
strata, as a symmetric monoidal category: an object triangulates its image, and so does some bordism
in each class. -/
theorem exists_equivalence (H : TriangulationsMatch D F) :
    ∃ (G : DefectObj D ⥤ DecoratedClosed F) (_ : G.Braided) (a : ∀ M, Triangulation M (G.obj M)),
      G.IsEquivalence ∧ ∀ {M N : DefectObj D} (f : M ⟶ N), Triangulates (a M) (a N) f (G.map f) :=
  H.matching.exists_equivalence

end TriangulationsMatch

end DefectTQFT
