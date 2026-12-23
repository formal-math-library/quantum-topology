/-
The suspended types of spheres.
-/
import Canon.Lemmas.ComplementaryLemmas.SuspendedType.TruncationMap
import Canon.Lemmas.ComplementaryLemmas.SuspendedType.Witnesses.Invariance
import Canon.Lemmas.HomotopyGroup.BasedMapCube
import Canon.Lemmas.Topology.Collapse

/-!
# The suspended types of spheres

A sphere is a Hausdorff space with a loop of cubes that collapses exactly the boundary of the cube.
It is homotopy equivalent to the realisation of its singular set, and its suspension is a sphere.
So the first homotopy group of its suspended type that does not vanish is infinite cyclic.

## Main results

* `ComplementaryLemmas.homotopic_of_counit_comp`: maps to the realisation of a singular set are determined
  up to homotopy by their evaluation.
* `ComplementaryLemmas.nonempty_pi_suspension_truncation_mulEquiv`: the homotopy group for a sphere.
* `ComplementaryLemmas.nonempty_pi_suspension_truncation_circle`: the case of the circle.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite Set DeltaGeneratedQuillen CobordismProgram.Realization
open scoped unitInterval Topology Topology.Homotopy

namespace ComplementaryLemmas

/-- Every map from a realisation to the realisation of a Kan complex is homotopic to a realised
map. -/
theorem exists_homotopic_toTop_map {K L : SSet.{u}} [SSet.KanComplex L]
    (a : C(SSet.toTop.obj K, SSet.toTop.obj L)) :
    ∃ φ : K ⟶ L, a.Homotopic (SSet.toTop.map φ).hom := by
  obtain ⟨φ, -, h⟩ := SSet.exists_hom_homotopicRel (⊥ : K.Subcomplex)
    (SSet.Subcomplex.isInitialBot.to L) a fun x => by
      obtain ⟨n, ⟨_, hs⟩, -, -⟩ := SSet.exists_simplexMap_eq x
      exact hs.elim
  exact ⟨φ, h.homotopic⟩

/-- Two maps from a realisation to the realisation of a singular set are homotopic if they are so
after the evaluation of singular simplices. -/
theorem homotopic_of_counit_comp {K : SSet.{u}} {T : TopCat.{u}}
    {a b : C(SSet.toTop.obj K, SSet.toTop.obj (TopCat.toSSet.obj T))}
    (h : ((sSetTopAdj.counit.app T).hom.comp a).Homotopic ((sSetTopAdj.counit.app T).hom.comp b)) :
    a.Homotopic b := by
  obtain ⟨φ, hφ⟩ := exists_homotopic_toTop_map a
  obtain ⟨ψ, hψ⟩ := exists_homotopic_toTop_map b
  refine hφ.trans (ContinuousMap.Homotopic.trans ?_ hψ.symm)
  have h' : ((sSetTopAdj.homEquiv K T).symm φ).hom.Homotopic
      ((sSetTopAdj.homEquiv K T).symm ψ).hom := by
    rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
    exact ((ContinuousMap.Homotopic.refl _).comp hφ.symm).trans
      (h.trans ((ContinuousMap.Homotopic.refl _).comp hψ))
  rw [← mk_homEquiv_eq_iff, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h'
  refine (mk_homEquiv_eq_iff (SSet.toTop.map φ) (SSet.toTop.map ψ)).1 ?_
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  exact (congrArg _ (sSetTopAdj.unit.naturality φ)).symm.trans
    ((HigherCat.HomotopyClass.mk_comp_congr_left h' _).trans
      (congrArg _ (sSetTopAdj.unit.naturality ψ)))

section Sphere

variable {T : TopCat.{u}} [T2Space T] {n : ℕ} {q : T} {c : Ω^ (Fin (n + 1)) T q}

/-- The point of a sphere is cofibred. -/
theorem cofibred_of_isCollapse (hc : GenLoop.IsCollapse c) : Topology.Cofibred ({q} : Set T) := by
  have h := (Topology.cofibred_cubeBoundary (n + 1)).image_of_isCollapse subset_rfl (q := c)
    ⟨c.1.continuous.isClosedMap.isQuotientMap c.1.continuous hc.surjective, fun u u' =>
      ⟨fun h => (hc.mem_boundary_or_eq u u' h).symm, by
        rintro (rfl | ⟨h, h'⟩)
        exacts [rfl, (c.2 u h).trans (c.2 u' h').symm]⟩⟩
  convert h
  refine subset_antisymm ?_ ?_
  · rintro _ rfl
    exact ⟨fun _ => 0, ⟨0, Or.inl rfl⟩, c.2 _ ⟨0, Or.inl rfl⟩⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact c.2 u hu

/-- A sphere is homotopy equivalent to the realisation of its singular set. -/
theorem isHomotopyEquiv_counit_of_isCollapse (hc : GenLoop.IsCollapse c) :
    (sSetTopAdj.counit.app T).hom.IsHomotopyEquiv := by
  obtain ⟨a, ha⟩ := (bijective_piMap_counit q n).2 (Quotient.mk' c)
  induction a using Quotient.inductionOn' with | h γ => ?_
  obtain ⟨H⟩ := Quotient.exact' ha
  obtain ⟨G, hG⟩ := hc.exists_eq_comp (Z := Unit) (γ.1.comp ContinuousMap.snd)
    fun _ u hu => γ.2 u hu
  obtain ⟨K, hK⟩ := hc.exists_eq_comp (Z := I) H.toContinuousMap fun t u hu =>
    (H.eq_fst t hu).trans (GenLoop.boundary _ u hu)
  let g : C(T, SSet.toTop.obj (TopCat.toSSet.obj T)) := ⟨fun x => G ((), x), by fun_prop⟩
  have hg : ((sSetTopAdj.counit.app T).hom.comp g).Homotopic (.id T) :=
    ⟨⟨K, fun x => by
      obtain ⟨u, rfl⟩ := hc.surjective x
      exact (hK 0 u).trans ((H.apply_zero u).trans
        (congrArg (sSetTopAdj.counit.app T).hom (hG () u).symm)), fun x => by
      obtain ⟨u, rfl⟩ := hc.surjective x
      exact (hK 1 u).trans (H.apply_one u)⟩⟩
  exact ⟨g, homotopic_of_counit_comp (hg.comp (.refl _)), hg⟩

end Sphere

open PointedTopCat in
/-- The suspension of a sphere is a sphere. -/
theorem exists_isCollapse_suspension {X : PointedTopCat.{u}} {n : ℕ}
    {c : Ω^ (Fin (n + 1)) X.right X.pt} (hc : GenLoop.IsCollapse c) :
    ∃ c' : Ω^ (Fin (n + 2)) (suspension.obj X).right (suspension.obj X).pt,
      GenLoop.IsCollapse c' := by
  have hb : ∀ t : Fin (n + 2) → I, SuspensionCollapsed X.pt (c (Fin.init t), t (Fin.last _)) ↔
      t ∈ Cube.boundary (Fin (n + 2)) := fun t =>
    (or_congr_left ⟨hc.mem_boundary, fun h => c.2 _ h⟩).trans
      (Fin.exists_fin_succ' (P := fun i => t i = 0 ∨ t i = 1)).symm
  refine ⟨⟨⟨fun t => Quot.mk _ (c (Fin.init t), t (Fin.last _)), continuous_quot_mk.comp
    ((c.1.continuous.comp (continuous_pi fun j => continuous_apply j.castSucc)).prodMk
      (continuous_apply _))⟩, fun t ht => (suspension_mk_eq_pt_iff X _).2 ((hb t).2 ht)⟩,
    fun z => ?_, fun t t' h => ?_⟩
  · obtain ⟨⟨x, s⟩, rfl⟩ := Quot.exists_rep z
    obtain ⟨u, rfl⟩ := hc.surjective x
    exact ⟨Fin.snoc u s, congrArg (Quot.mk _) (Prod.ext (by simp) (by simp))⟩
  · rcases (suspension_mk_eq_mk_iff X _ _).1 h with h | h
    · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      rcases hc.mem_boundary_or_eq _ _ h₁ with ⟨h, h'⟩ | h₁
      · exact Or.inl ⟨(hb t).1 (Or.inl (c.2 _ h)), (hb t').1 (Or.inl (c.2 _ h'))⟩
      · refine Or.inr ?_
        rw [← Fin.snoc_init_self t, ← Fin.snoc_init_self t', h₁]
        exact congrArg _ h₂
    · exact Or.inl ⟨(hb t).1 h.1, (hb t').1 h.2⟩

/-- **The suspended type of a sphere.** If `X` is a sphere of dimension `n + 1`, then the homotopy
group of degree `n + 2` of the truncated suspension is infinite cyclic. -/
theorem nonempty_pi_suspension_truncation_mulEquiv {X : PointedTopCat.{u}} [T2Space X.right]
    {n m : ℕ} {c : Ω^ (Fin (n + 1)) X.right X.pt} (hc : GenLoop.IsCollapse c) (hm : n + 1 < m) :
    Nonempty (π_ (n + 2) ((singularRealization ⋙ PointedTopCat.suspension ⋙
        postnikovTruncation m).obj X).right
      ((singularRealization ⋙ PointedTopCat.suspension ⋙ postnikovTruncation m).obj X).pt ≃*
        Multiplicative ℤ) := by
  obtain ⟨c', hc'⟩ := exists_isCollapse_suspension hc
  have := PointedTopCat.t2Space_suspension X
  obtain ⟨e⟩ := nonempty_pi_postnikovTruncation_mulEquiv hm
    (PointedTopCat.suspension.obj (singularRealization.obj X))
  let f : singularRealization.obj X ⟶ X := Under.homMk (sSetTopAdj.counit.app X.right) (by
    ext
    exact counit_pointOf X.pt)
  have hf := isWeakHomotopyEquiv_of_isHomotopyEquiv (isHomotopyEquiv_suspension_map (f := f)
    (cofibred_realizationPoint _) (cofibred_of_isCollapse hc)
    (isHomotopyEquiv_counit_of_isCollapse hc))
  have key : ∀ {S T : Type u} [TopologicalSpace S] [TopologicalSpace T] {g : C(S, T)} {x : S}
      {y : T} (h : g x = y), g.IsWeakHomotopyEquiv → Function.Bijective (piMap g h (n + 2)) := by
    rintro S T _ _ g x _ rfl hg
    exact hg.2 (n + 2) x
  have hz : Function.Bijective (zpowersHom _ (GenLoop.homotopyClass c')) := hc'.bijective_zpow
  exact ⟨e.trans ((MulEquiv.ofBijective (MonoidHom.mk' _ (piMap_mul _ _ (n + 1)))
    (key (PointedTopCat.hom_pt (PointedTopCat.suspension.map f)) hf)).trans
      (MulEquiv.ofBijective _ hz).symm)⟩

/-- The circle is a sphere of dimension one. -/
theorem exists_isCollapse_circle : ∃ c : Ω^ (Fin 1) Circle 1, GenLoop.IsCollapse c := by
  have h1 : Circle.exp (2 * Real.pi) = 1 := by simp
  refine ⟨⟨⟨fun t => Circle.exp (2 * Real.pi * t 0), by fun_prop⟩, fun t ht => ?_⟩, fun z => ?_,
    fun t t' h => ?_⟩
  · obtain ⟨i, hi⟩ := ht
    obtain rfl := Fin.eq_zero i
    rcases hi with hi | hi <;> simp [hi, h1]
  · obtain ⟨y, ⟨hy₀, hy₁⟩, hy⟩ :=
      Circle.periodic_exp.exists_mem_Ico₀ Real.two_pi_pos (Complex.arg z)
    refine ⟨fun _ => ⟨y / (2 * Real.pi), by positivity, (div_le_one Real.two_pi_pos).2 hy₁.le⟩, ?_⟩
    refine Eq.trans (congrArg Circle.exp (mul_div_cancel₀ _ Real.two_pi_pos.ne')) (hy.symm.trans ?_)
    exact Circle.exp_arg z
  · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    have hm' : (t 0 : ℝ) = t' 0 + m :=
      mul_left_cancel₀ Real.two_pi_pos.ne' (by rw [hm]; ring)
    have h0 := (t 0).2
    have h0' := (t' 0).2
    have hm1 : m < 2 := by exact_mod_cast (by linarith [h0.2, h0'.1] : (m : ℝ) < 2)
    have hm2 : -2 < m := by exact_mod_cast (by linarith [h0.1, h0'.2] : (-2 : ℝ) < m)
    obtain rfl | rfl | rfl : m = -1 ∨ m = 0 ∨ m = 1 := by omega
    · refine Or.inl ⟨⟨0, Or.inl (Subtype.ext ?_)⟩, ⟨0, Or.inr (Subtype.ext ?_)⟩⟩ <;>
        push_cast at hm' ⊢ <;> linarith [h0.1, h0'.2]
    · exact Or.inr (funext fun i => by
        obtain rfl := Fin.eq_zero i
        exact Subtype.ext (by simpa using hm'))
    · refine Or.inl ⟨⟨0, Or.inr (Subtype.ext ?_)⟩, ⟨0, Or.inl (Subtype.ext ?_)⟩⟩ <;>
        push_cast at hm' ⊢ <;> linarith [h0.2, h0'.1]

/-- **The suspended type of the circle**: its second homotopy group is infinite cyclic. -/
theorem nonempty_pi_suspension_truncation_circle {m : ℕ} (hm : 1 < m) :
    Nonempty (π_ 2 ((singularRealization ⋙ PointedTopCat.suspension ⋙
        postnikovTruncation m).obj (PointedTopCat.of Circle 1)).right
      ((singularRealization ⋙ PointedTopCat.suspension ⋙
        postnikovTruncation m).obj (PointedTopCat.of Circle 1)).pt ≃* Multiplicative ℤ) := by
  have : T2Space (PointedTopCat.of Circle 1).right := inferInstanceAs (T2Space Circle)
  obtain ⟨c, hc⟩ := exists_isCollapse_circle
  exact nonempty_pi_suspension_truncation_mulEquiv (X := PointedTopCat.of Circle 1) hc hm

end ComplementaryLemmas

end
