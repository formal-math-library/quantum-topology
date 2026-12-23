/-
A surgery on the flat 3-torus, along the solid tori of its Y-clasper, whose result has a
non-commutative fundamental group.
-/
import Canon.Lemmas.Clasper.TorusY.Charts
import Canon.Lemmas.Clasper.TorusY.LoopsNodeTwo
import Canon.Lemmas.Clasper.TorusY.LoopsLeafV
import Canon.Lemmas.Clasper.TorusY.LoopsLeafP
import Canon.Lemmas.FundamentalGroup.Commute
import Canon.Lemmas.Manifold3.SurgeryFactor
import Canon.Lemmas.Manifold3.OrientedSurgeryClosed

/-!
# The fundamental group of the surgery along the Y-clasper of the 3-torus

The six solid tori of the Y-clasper of the flat 3-torus (`Clasper.TorusY.torusYChart`), two for
each edge, form a tube around a link of six components.  The surgery along this tube, framed by
the parallels, changes the manifold: the result has a non-commutative fundamental group, while
that of the torus is commutative.

The proof maps the fundamental group of the result onto a non-commutative group.  The two sheet
functions of `Clasper.TorusY.IsSheetData` give, for any two elements `x`, `y` of a group, a
crossing function on the paths of the link complement (`FundamentalGroup.IsSheetCocycle`), hence
a homomorphism of its fundamental group.  For two involutions it is trivial on the parallels of
the six components of the link, so it factors through the fundamental group of the result of the
surgery (`Manifold3.IsOrientedDehnSurgery.exists_continuousMap_complementOf_factor`); and it
sends a vertical loop to `y` and a planar loop to `x⁻¹`.  Two transpositions of three letters do
not commute.

Nothing here mentions surgery on claspers: the statements are about the tube and the surgery
along it, so they serve also where that notion is varied.

## Main statements

* `Clasper.TorusY.mul_comm_fundamentalGroup_flatTorus`: the fundamental group of a flat torus is
  commutative.
* `Clasper.TorusY.exists_mul_ne_mul_of_isOrientedDehnSurgery`: every surgery along the solid
  tori of the model atlas, for any disc compression, has a non-commutative fundamental group.
* `Clasper.TorusY.isSurgeryTube_torusY`: these solid tori are a system of solid tori of the
  clasper.
* `Clasper.TorusY.exists_isOrientedDehnSurgery_mul_ne_mul`: such a surgery exists, with a closed
  oriented 3-manifold as its result.
-/

open scoped Manifold ContDiff Topology
open Set FundamentalGroup

noncomputable section

namespace Clasper.TorusY

/-- The point of the standard solid torus at the angle of the point `e^{is}` of the unit circle
is the point at the angle `s`. -/
theorem stdTube_arg_exp (s : ℝ) (w : ℂ) :
    stdTube (((Circle.exp s : Circle) : ℂ).arg, w) = stdTube (s, w) := by
  rw [stdTube_arg]
  unfold stdTube
  have h3 : ((Circle.exp s : Circle) : ℂ) ^ 3 = Complex.exp (((3 * s : ℝ) : ℂ) * Complex.I) := by
    rw [Circle.coe_exp, ← Complex.exp_nat_mul]
    push_cast
    ring_nf
  rw [h3, Complex.exp_ofReal_mul_I_im, Circle.coe_exp]

/-- The value of a function of paths does not change when the ends of a path are renamed. -/
theorem apply_cast {X : Type*} [TopologicalSpace X] {H : Type*} (Ψ : ∀ p q : X, Path p q → H)
    {p q p' q' : X} (γ : Path p q) (hp : p' = p) (hq : q' = q) :
    Ψ _ _ (γ.cast hp hq) = Ψ _ _ γ := by
  subst hp hq
  rfl

/-- The fundamental group of the flat torus is commutative at every base point. -/
theorem mul_comm_fundamentalGroup_flatTorus (d : ℕ) (x : Manifold.FlatTorus d)
    (p q : FundamentalGroup (Manifold.FlatTorus d) x) : p * q = q * p :=
  FundamentalGroup.mul_comm_of_malcev (fun a b c => a - b + c) (by fun_prop)
    (fun a b => sub_add_cancel a b) (fun b c => by simp) x p q

section Parallel

variable {wallT liftT conePT coneVT : Manifold.FlatTorus 3 → Circle} {A B : C(LinkCompl, Circle)}
  {H : Type*} [Group H] {x y : H} {Ψ : ∀ p q : LinkCompl, Path p q → H}

/-- **The crossing function of two involutions is trivial on the six parallels.** -/
theorem exists_psi_parallel_eq_one (hd : IsSheetData wallT liftT conePT coneVT)
    (hA : ∀ q : LinkCompl, A q = sheetA wallT conePT q)
    (hB : ∀ q : LinkCompl, B q = sheetB liftT coneVT q) (hΨ : IsSheetCocycle A B x y Ψ)
    (hx : x * x = 1) (hy : y * y = 1) (v : Fin 3 ⊕ Fin 0 ⊕ Fin 1 × Fin 3) (c : C(ℝ, LinkCompl))
    (hc : ∀ s, (c s : Manifold.FlatTorus 3) =
      torusYChart (endConstituent v) (slotRot (endSlot v) (stdTube (s, 1)))) :
    ∃ a : ℝ, Ψ _ _ (arcPath c a (a + 2 * Real.pi)) = 1 := by
  rcases v with k | d | ⟨i, k⟩
  · have hc' : ∀ s, (c s : Manifold.FlatTorus 3) =
        toTorus (![leafP, leafV, leafS] k (stdTube (s, 1))) := fun s => by
      rw [hc s]
      simp [endConstituent, endSlot, torusYChart, torusYModel, slotRot_zero]
    fin_cases k
    · exact ⟨_, psi_parallel_leafP hd hA hB hΨ hx c hc'⟩
    · exact ⟨_, psi_parallel_leafV hd hA hB hΨ hy c hc'⟩
    · exact ⟨0, psi_parallel_leafS hd hA hB hΨ c hc' 0⟩
  · exact d.elim0
  · have hc' : ∀ s, (c s : Manifold.FlatTorus 3) = toTorus (slotRot k (stdTube (s, 1))) :=
      fun s => by
        rw [hc s]
        simp [endConstituent, endSlot, torusYChart, torusYModel]
    fin_cases k
    · exact ⟨0, psi_parallel_node_zero hd hA hB hΨ c
        (fun s => by rw [hc' s]; simp [slotRot_zero]) 0⟩
    · exact ⟨0, psi_parallel_node_one hd hA hB hΨ c hc' 0⟩
    · exact ⟨_, psi_parallel_node_two hd hA hB hΨ hy c hc'⟩

end Parallel

variable {ρ : ℂ → ℂ} {c : ℕ} {e : Fin c ≃ Fin 3 × Bool}
  {L : Knot.Link (𝓡 3) (Manifold.FlatTorus 3) c} {T : Knot.Tube L}

/-- The link of the solid tori of the Y-clasper of the torus, in its model atlas, is the union
of the six cores. -/
theorem coe_complementOf_univ (hρ : IsDiscCompression ρ)
    (hT : ∀ j, T j = placeTube torusYChart ρ (flatYEnds.symm (e j))) :
    ((L.complementOf Finset.univ : TopologicalSpace.Opens (Manifold.FlatTorus 3)) :
      Set (Manifold.FlatTorus 3)) = torusYCoresᶜ := by
  ext q
  change q ∈ L.complementOf Finset.univ ↔ q ∉ torusYCores
  rw [Knot.Link.mem_complementOf, torusYCores, mem_iUnion, not_exists]
  have hL : ∀ j t, L j t = torusYChart (endConstituent (flatYEnds.symm (e j)))
      (slotRot (endSlot (flatYEnds.symm (e j))) (stdTube (t, 0))) := fun j t => by
    rw [← T.core j t, hT j]
    exact placeTube_of_norm_le_one _ hρ _ t (by simp)
  constructor
  · rintro h v ⟨t, rfl⟩
    refine h (e.symm (flatYEnds v)) (Finset.mem_univ _) t ?_
    rw [hL, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  · intro h j _ t ht
    exact h (flatYEnds.symm (e j)) ⟨t, (hL j t).symm.trans ht⟩

/-- **Surgery on the Y-clasper of the 3-torus has a non-commutative fundamental group.**  Let
`T` be the tube of the six solid tori of the Y-clasper of the torus in its model atlas, for a
disc compression `ρ`, listed in any order.  Every oriented manifold obtained from the torus by
surgery along `T`, framed by the parallels, has two elements of its fundamental group at some
point which do not commute. -/
theorem exists_mul_ne_mul_of_isOrientedDehnSurgery (hρ : IsDiscCompression ρ)
    (hT : ∀ j, T j = placeTube torusYChart ρ (flatYEnds.symm (e j)))
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] {oN : Manifold.Orientation (𝓡 3) N}
    (hs : Manifold3.IsOrientedDehnSurgery (Manifold.FlatTorus.orientation 3) T (fun _ => 0)
      (fun _ => 1) oN) :
    ∃ (b : N) (p q : FundamentalGroup N b), p * q ≠ q * p := by
  have hcon : ConnectedSpace (Manifold.FlatTorus 3) :=
    inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin 3)))
  have hloc : LocallyPathConnectedSpace (Manifold.FlatTorus 3) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  have hpc : PathConnectedSpace (Manifold.FlatTorus 3) :=
    pathConnectedSpace_iff_connectedSpace.2 hcon
  obtain ⟨ε, -, -, hεf⟩ := hs.exists_continuousMap_complementOf_factor
  have hset := coe_complementOf_univ hρ hT
  let Θ : L.complementOf Finset.univ ≃ₜ LinkCompl := Homeomorph.setCongr hset
  obtain ⟨wallT, liftT, conePT, coneVT, hd⟩ := exists_isSheetData
  let A : C(LinkCompl, Circle) := ⟨fun q => sheetA wallT conePT q,
    continuousOn_iff_continuous_domRestrict.1 hd.continuousOn_sheetA⟩
  let B : C(LinkCompl, Circle) := ⟨fun q => sheetB liftT coneVT q,
    continuousOn_iff_continuous_domRestrict.1 hd.continuousOn_sheetB⟩
  have hA : ∀ q : LinkCompl, A q = sheetA wallT conePT q := fun _ => rfl
  have hB : ∀ q : LinkCompl, B q = sheetB liftT coneVT q := fun _ => rfl
  -- two transpositions of three letters
  let x : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let y : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hx : x * x = 1 := Equiv.swap_mul_self 0 1
  have hy : y * y = 1 := Equiv.swap_mul_self 1 2
  have hxy : x⁻¹ * y ≠ y * x⁻¹ := by decide
  obtain ⟨Ψ, hΨ⟩ := exists_isSheetCocycle A B (fun q => hd.sheetA_ne_one_or q.2) x y
  -- the base point, on the vertical and on the planar loop
  have hb : toTorus (-6, 82 / 5) ∉ torusYCores := by
    have := toTorus_vertical_notMem 0
    rwa [mul_zero, add_zero] at this
  let y₀ : L.complementOf Finset.univ := ⟨toTorus (-6, 82 / 5), by
    change toTorus (-6, 82 / 5) ∈ ((L.complementOf Finset.univ :
      TopologicalSpace.Opens (Manifold.FlatTorus 3)) : Set (Manifold.FlatTorus 3))
    rw [hset]
    exact hb⟩
  obtain ⟨φ, hφ, hkill⟩ := hΨ.exists_monoidHom (Θ y₀)
  -- the homomorphism kills the six parallels
  have hpar : ∀ (i : Fin c) (γ : C(Circle, L.complementOf Finset.univ)),
      (∀ z : Circle, (γ z : Manifold.FlatTorus 3) = T i ((z : ℂ).arg, 1)) →
        KillsLoop (φ.comp (FundamentalGroup.map (Θ : C(L.complementOf Finset.univ, LinkCompl))
          y₀)) γ := by
    intro i γ hγ g hg
    rw [MonoidHom.comp_apply]
    refine hkill ((Θ : C(L.complementOf Finset.univ, LinkCompl)).comp γ) ?_ _ (hg.map _)
    obtain ⟨a, ha⟩ := exists_psi_parallel_eq_one hd hA hB hΨ hx hy (flatYEnds.symm (e i))
      (((Θ : C(L.complementOf Finset.univ, LinkCompl)).comp γ).comp
        ⟨Circle.exp, Circle.exp.continuous⟩) fun s => by
          change (γ (Circle.exp s) : Manifold.FlatTorus 3) = _
          rw [hγ, hT i, placeTube_of_norm_le_one _ hρ _ _ (by simp), stdTube_arg_exp]
    exact (hΨ.circleLoop_eq_one_iff _ a).2 ha
  obtain ⟨ψ, hψ⟩ := hεf y₀ _ hpar
  -- the vertical loop
  let cv : C(ℝ, LinkCompl) := ⟨fun s => ⟨toTorus (-6 + 16 * s, 82 / 5), toTorus_vertical_notMem s⟩,
    Continuous.subtype_mk (continuous_toTorus.comp (by fun_prop)) _⟩
  have hv0 : Θ y₀ = cv 0 := Subtype.ext (by
    change toTorus (-6, 82 / 5) = toTorus (-6 + 16 * 0, 82 / 5)
    rw [mul_zero, add_zero])
  have hv1 : Θ y₀ = cv 1 := Subtype.ext (by
    change toTorus (-6, 82 / 5) = toTorus (-6 + 16 * 1, 82 / 5)
    rw [← toTorus_add_period (-6, 82 / 5) 1 0 0]
    congr 1
    simp [period])
  have hΨv : Ψ _ _ ((arcPath cv 0 1).cast hv0 hv1) = y⁻¹ :=
    (apply_cast Ψ _ hv0 hv1).trans (psi_vertical hd hA hB hΨ cv fun _ => rfl)
  -- the planar loop
  let cp : C(ℝ, LinkCompl) := ⟨fun s => ⟨toTorus (-6, 82 / 5 + s * (28 * Real.pi * Complex.I)),
    toTorus_planar_notMem s⟩, Continuous.subtype_mk (continuous_toTorus.comp (by fun_prop)) _⟩
  have hp0 : Θ y₀ = cp 0 := Subtype.ext (by
    change toTorus (-6, 82 / 5) = toTorus (-6, 82 / 5 + ((0 : ℝ) : ℂ) * (28 * Real.pi * Complex.I))
    rw [Complex.ofReal_zero, zero_mul, add_zero])
  have hp1 : Θ y₀ = cp 1 := Subtype.ext (by
    change toTorus (-6, 82 / 5) = toTorus (-6, 82 / 5 + ((1 : ℝ) : ℂ) * (28 * Real.pi * Complex.I))
    rw [← toTorus_add_period (-6, 82 / 5) 0 1 0]
    congr 1
    simp [period])
  have hΨp : Ψ _ _ ((arcPath cp 0 1).cast hp0 hp1) = x :=
    (apply_cast Ψ _ hp0 hp1).trans (psi_planar hd hA hB hΨ cp fun _ => rfl)
  -- their classes, in the complement and in the new manifold
  obtain ⟨gv, hgv⟩ := (map_homeomorph_bijective Θ y₀).2
    (fromPath (Path.Homotopic.Quotient.mk ((arcPath cv 0 1).cast hv0 hv1)))
  obtain ⟨gp, hgp⟩ := (map_homeomorph_bijective Θ y₀).2
    (fromPath (Path.Homotopic.Quotient.mk ((arcPath cp 0 1).cast hp0 hp1)))
  have hψv : ψ (FundamentalGroup.map ε y₀ gv) = y := by
    have h1 := DFunLike.congr_fun hψ gv
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hgv, hφ, hΨv, inv_inv] at h1
    exact h1
  have hψp : ψ (FundamentalGroup.map ε y₀ gp) = x⁻¹ := by
    have h1 := DFunLike.congr_fun hψ gp
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hgp, hφ, hΨp] at h1
    exact h1
  refine ⟨ε y₀, FundamentalGroup.map ε y₀ gp, FundamentalGroup.map ε y₀ gv, fun h => hxy ?_⟩
  have h2 := congrArg ψ h
  rwa [map_mul, map_mul, hψv, hψp] at h2

/-- The solid tori of the model atlas of the Y-clasper of the torus, for the radial disc
compression, form a system of solid tori of the clasper, inside the union of its star charts. -/
theorem isSurgeryTube_torusY :
    torusY.IsSurgeryTube (⋃ a, torusYChart a '' chartDomain a)
      (fun v => placeTube torusYChart discCompress (flatYEnds.symm v)) :=
  ⟨flatYEnds, fun _ => false, torusYChart, isAtlas_torusY, rfl,
    fun (v : Fin 3 ⊕ Fin 0 ⊕ Fin 1 × Fin 3) t w hw =>
      (congrArg (fun x => placeTube torusYChart discCompress x (t, w))
        (flatYEnds.symm_apply_apply v)).trans
        (placeTube_of_norm_le_one _ isDiscCompression_discCompress v t hw)⟩

/-- **A surgery on the 3-torus with a non-commutative fundamental group.**  The six solid tori
of the Y-clasper of the flat 3-torus form a tube around a link, and some closed oriented
3-manifold is obtained from the torus by the surgery along it, framed by the parallels; its
fundamental group, at some point, is not commutative. -/
theorem exists_isOrientedDehnSurgery_mul_ne_mul :
    ∃ (c : ℕ) (e : Fin c ≃ Fin 3 × Bool) (L : Knot.Link (𝓡 3) (Manifold.FlatTorus 3) c)
      (T : Knot.Tube L) (N : BordismB.ClosedOrientedManifold 3),
      (∀ j, T j = placeTube torusYChart discCompress (flatYEnds.symm (e j))) ∧
        Manifold3.IsOrientedDehnSurgery (Manifold.FlatTorus.orientation 3) T (fun _ => 0)
          (fun _ => 1) N.orientation ∧
        ∃ (b : N.carrier) (p q : FundamentalGroup N.carrier b), p * q ≠ q * p := by
  obtain ⟨c, e, L, T, hT, hTo⟩ := isAtlas_torusY.exists_tube isDiscCompression_discCompress
  obtain ⟨N, hN⟩ := Manifold3.exists_closed_isOrientedDehnSurgery
    ({ carrier := Manifold.FlatTorus 3
       orientation := Manifold.FlatTorus.orientation 3 } : BordismB.ClosedOrientedManifold 3) T hTo
    (p := fun _ => 0) (q := fun _ => 1) fun _ => isCoprime_zero_left.2 isUnit_one
  exact ⟨c, e, L, T, N, hT, hN,
    exists_mul_ne_mul_of_isOrientedDehnSurgery isDiscCompression_discCompress hT hN⟩

end Clasper.TorusY
