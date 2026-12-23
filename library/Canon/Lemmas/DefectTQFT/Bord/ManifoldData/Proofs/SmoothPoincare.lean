/-
Defect data of manifolds and smooth structures on the sphere.
-/
import Canon.Lemmas.DefectTQFT.Bord.ManifoldData.MirrorSphere
import Canon.Lemmas.DefectTQFT.SmoothBord.TopModels
import Canon.Lemmas.FurtherTheory.PointDefects.StratumLinks
import Canon.Lemmas.FurtherTheory.RTDefect.Suspension
import Canon.Lemmas.OrientedStratified.SmoothSpheres

/-!
# Defect data and smooth structures on the sphere

Defect data whose spheres are complexes know no smooth structure, those whose spheres are manifolds
with smooth strata do.  If both are the same in dimension `n + 1`, then all smooth structures on the
topological sphere of dimension `n` are diffeomorphic, so that no exotic sphere exists.

## Main results

* `DefectTQFT.DefectData.ext_of_label`: data with one label of the top strata, and others of points
  only, are determined by their labels.
* `DefectTQFT.nonempty_diffeomorph_of_equiv`
-/

open Set Filter Topology OrientedStratified Stratification
open FurtherTheory.PointDefects (isoOfFaces)
open scoped ContDiff Manifold

universe u v

namespace DefectTQFT

open StratifiedComplex

/-- Complexes with one label on everything are equivalent if their underlying manifolds are. -/
theorem StratifiedComplex.equivalent_of_underlying {n c : ℕ} {L : Fin (n + 1) → Type u}
    {P Q : StratifiedComplex L c} {y : L (Fin.last n)}
    (hP : ∀ s ∈ P.faces, P.label s = some ⟨Fin.last n, y⟩)
    (hQ : ∀ s ∈ Q.faces, Q.label s = some ⟨Fin.last n, y⟩)
    (h : Equivalent P.underlying Q.underlying) : Equivalent P Q := by
  have key {R : StratifiedComplex L c} (hR : ∀ s ∈ R.faces, R.label s = some ⟨Fin.last n, y⟩)
      (s : Finset ℕ) (hs : R.IsTop s) :
      R.underlying.IsTop s ∧ R.orient s = R.underlying.orient s := by
    obtain ⟨z, hz, hc⟩ := hs
    obtain rfl := Option.some_inj.1 (hz.symm.trans (hR s (by rw [mem_faces, hz]; rfl)))
    have ht : R.underlying.IsTop s := ⟨_, congrArg (Option.map _) hz, hc⟩
    exact ⟨ht, (orient_underlying ht).2.symm⟩
  refine h.map fun e => isoOfFaces e (faces_underlying P).symm (faces_underlying Q).symm
    (fun s hs t ht _ => ?_) (key hP) (key hQ)
  rw [hP s (faces_underlying P ▸ hs), hQ t (faces_underlying Q ▸ ht)]

/-- Data with one label of the top strata and none of those between the points and them are
determined by their labels. -/
theorem DefectData.ext_of_label {n : ℕ} {D D' : DefectData.{u} (n + 1)} (h : D.Label = D'.Label)
    (h0 : ∀ i : Fin n, IsEmpty (D.Label i.castSucc.succ)) (y : D.Label (Fin.last (n + 1)))
    (hy : ∀ z, z = y) : D = D' := by
  obtain ⟨L, a, hn, he⟩ := D
  obtain ⟨L', a', hn', he'⟩ := D'
  obtain rfl : L = L' := h
  have hl (S : StratifiedComplex L 1) (s : Finset ℕ) (hs : s ∈ S.faces) :
      S.label s = some ⟨Fin.last (n + 1), y⟩ := by
    obtain ⟨⟨i, z⟩, hz⟩ := Option.isSome_iff_exists.1 hs
    have hi := S.card_le hz
    have hs' := (nonempty_of_mem_faces hs).card_pos
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
    · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
      · simp only [Fin.castSucc_zero, Fin.val_zero] at hi
        omega
      · exact (h0 i).elim z
    · rw [hz, hy z]
  obtain rfl : a = a' := funext fun i => funext fun x => funext fun ε => by
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
    · obtain ⟨S, hS, -, o, e⟩ := he 0 x ε
      obtain ⟨S', hS', -, o', e'⟩ := he' 0 x ε
      rw [← hS, ← hS']
      exact class_mk_eq_mk_iff.2 (equivalent_of_underlying (hl S) (hl S')
        (equivalence_equivalent.trans e (equivalence_equivalent.trans
          (FurtherTheory.equivalent_joinSphere (by simp) o o' (equivalence_equivalent.refl _))
            (equivalence_equivalent.symm e'))))
    · exact (h0 i).elim x
  rfl


/-- If defect data are those of manifolds with smooth strata, decorated spheres with one label that
have mirror images are isomorphic. -/
theorem equivalent_of_equiv {n : ℕ}
    (h : ∃ e : {D : DefectData.{u} (n + 1) // Nonempty (D.Label (Fin.last (n + 1)))} ≃
      ManifoldDefectData.{u} (n + 1), ∀ D, (e D).Label = D.1.Label ∧
        ∀ F, D.1.IsTriangulationOf F ↔ e D = ⟨D.1.Label, D.2, F⟩)
    {L : Fin (n + 2) → Type u} (x : L 0) (h0 : ∀ i : Fin n, IsEmpty (L i.castSucc.succ))
    (y : L (Fin.last (n + 1))) (hy : ∀ z, z = y) {F : (adjacencyLevel n).Maps fun i => L i.succ}
    {S T S' T' : modelledSpheres ((adjacencyLevel n).models F)} (hS : S.1.rev.Equivalent T.1)
    (hS' : S'.1.rev.Equivalent T'.1) : S.1.Equivalent S'.1 := by
  obtain ⟨e, he⟩ := h
  have hl (G : (adjacencyLevel (n + 1)).Maps L) : (e.symm ⟨L, ⟨y⟩, G⟩).1.Label = L := by
    rw [← (he _).1, e.apply_symm_apply]
  have hG (G G' : (adjacencyLevel (n + 1)).Maps L) : G = G' := by
    obtain ⟨z, hz⟩ : ∃ z : (e.symm ⟨L, ⟨y⟩, G⟩).1.Label (Fin.last (n + 1)), ∀ w, w = z := by
      rw [hl]; exact ⟨y, hy⟩
    have := e.symm.injective (Subtype.ext (DefectData.ext_of_label ((hl G).trans (hl G').symm)
      (by rw [hl]; exact h0) z hz))
    simpa using this
  have key (S T : modelledSpheres ((adjacencyLevel n).models F)) (hS : S.1.rev.Equivalent T.1) :
      ∃ f : {f : L 0 → ℤˣ → SphereClass ((adjacencyLevel n).models F) //
        ∀ x, (f x 1).IsReverse (f x (-1))}, f.1 x 1 = Quot.mk _ S :=
    ⟨⟨fun _ ε => if ε = 1 then Quot.mk _ S else Quot.mk _ T, fun _ => ⟨S, T, rfl, rfl, hS⟩⟩, rfl⟩
  obtain ⟨f, hf⟩ := key S T hS
  obtain ⟨f', hf'⟩ := key S' T' hS'
  obtain rfl : f = f' := eq_of_heq (Sigma.mk.inj (hG ⟨F, f⟩ ⟨F, f'⟩)).2
  exact SphereClass.mk_eq_mk_iff.1 (hf.symm.trans hf')

/-- A smooth structure on the topological sphere is that of a decorated sphere with one label. -/
theorem exists_decorated_of_smooth {n : ℕ} {L : Fin (n + 1) → Type v} (y : L (Fin.last n))
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] (k : M ≃ₜ UnitSphere n) :
    ∃ S : Decorated fullSpace L (UnitSphere n), S.IsSphereOriented ∧ S.IsTopOriented ∧
      (∀ x, x ∈ S.stratum n) ∧ letI := (S.strataAtlas n).chartedSpace
        Nonempty (M ≃ₘ⟮𝓡 n, 𝓡 n⟯ S.stratum n) := by
  obtain ⟨o, ho⟩ := exists_isSphereOriented n
  obtain ⟨S, hSo, ht, hS, hd⟩ := exists_diffeomorph k o
  exact ⟨{ toStratification := S, label _ := ⟨Fin.last n, y⟩, mem_stratum := hS,
           isLocallyConstant _ := IsLocallyConstant.const _ }, ho S hSo, ht, hS, hd⟩

/-- There is a system of adjacency maps for labels of the top strata alone. -/
theorem nonempty_maps {n : ℕ} {L : Fin (n + 1) → Type u} (h : ∀ i : Fin n, IsEmpty (L i.castSucc)) :
    Nonempty ((adjacencyLevel n).Maps L) := by
  induction n with
  | zero => exact ⟨⟨⟩⟩
  | succ n ih =>
    obtain ⟨F⟩ := ih (L := fun i => L i.succ) fun i => h i.succ
    have : IsEmpty (L 0) := h 0
    exact ⟨F, isEmptyElim, isEmptyElim⟩

open Metric in
/-- If defect data of dimension `n + 1` are those of manifolds with smooth strata, then all smooth
structures on the topological sphere of dimension `n` are diffeomorphic. -/
theorem nonempty_diffeomorph_of_equiv {n : ℕ}
    (h : ∃ e : {D : DefectData.{0} (n + 1) // Nonempty (D.Label (Fin.last (n + 1)))} ≃
      ManifoldDefectData.{0} (n + 1), ∀ D, (e D).Label = D.1.Label ∧
        ∀ F, D.1.IsTriangulationOf F ↔ e D = ⟨D.1.Label, D.2, F⟩)
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] (k : M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    Nonempty (M ≃ₘ⟮𝓡 n, 𝓡 n⟯ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  let L (i : Fin (n + 2)) : Type := PLift (i = 0 ∨ i = Fin.last (n + 1))
  have h0 (i : Fin n) : IsEmpty (L i.castSucc.succ) := ⟨fun ⟨h⟩ => by
    rcases h with h | h <;> simp [Fin.ext_iff] at h
    omega⟩
  obtain ⟨F⟩ := nonempty_maps (L := fun i => L i.succ) h0
  have key {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [IsManifold (𝓡 n) ∞ M] (k : M ≃ₜ UnitSphere n) :
      ∃ S T : modelledSpheres ((adjacencyLevel n).models F), S.1.rev.Equivalent T.1 ∧
        letI := (S.1.strataAtlas n).chartedSpace
        Nonempty (M ≃ₘ⟮𝓡 n, 𝓡 n⟯ S.1.stratum n) := by
    have hm {S : Decorated fullSpace (fun i => L i.succ) (UnitSphere n)} (h1 : S.IsSphereOriented)
        (h2 : S.IsTopOriented) (h3 : ∀ x, x ∈ S.stratum n) :
        S ∈ modelledSpheres ((adjacencyLevel n).models F) :=
      have := ChartedSpace.locallyConnectedSpace (Euc n) (UnitSphere n)
      ⟨isFrontierFinite_of_forall_mem h3, h1, h2, fun x => isModelledAt_of_mem_stratum h2 F (h3 x)⟩
    obtain ⟨S, h1, h2, h3, hd⟩ := exists_decorated_of_smooth (L := fun i => L i.succ) ⟨.inr rfl⟩ k
    obtain ⟨T, ⟨f, hf⟩, hT⟩ := Decorated.exists_rev_equivalent h1
    refine ⟨⟨S, hm h1 h2 h3⟩, ⟨T, hm hT (isTopOriented_of_forall fun x => ?_) fun x => ?_⟩,
      ⟨f, hf⟩, hd⟩
    · exact f.apply_symm_apply x ▸ (h2.topOrientedAt _).rev.map (hf (f.symm x)).1
    · exact f.apply_symm_apply x ▸ (mem_stratum_iff (hf (f.symm x)).1.2.1.self_of_nhds n).2 (h3 _)
  obtain ⟨S, T, hS, he⟩ := key k
  obtain ⟨S', T', hS', he'⟩ := key (Homeomorph.refl (UnitSphere n))
  let _ := (S.1.strataAtlas n).chartedSpace
  let _ := (S'.1.strataAtlas n).chartedSpace
  obtain ⟨e⟩ := he
  obtain ⟨e'⟩ := he'
  obtain ⟨d⟩ := (equivalent_of_equiv h (L := L) ⟨.inl rfl⟩ h0 ⟨.inr rfl⟩ (fun _ => rfl) hS
    hS').nonempty_diffeomorph n
  exact ⟨(e.trans d).trans e'.symm⟩

end DefectTQFT
