/-
Rouquier's 2-Kac–Moody algebra along maps of colours.
-/
import Canon.KacMoody.TwoCategory
import Canon.KacMoody.Grading
import Canon.Lemmas.KLR.Basic
import Canon.Bridge.Proofs.KacMoody.PresentedRelabel
import Mathlib.Data.Finset.Lattice.Basic

/-!
# Rouquier's 2-Kac–Moody algebra along maps of colours

A map `σ` of colours sends the letters, generators and relations of `KacMoody.A` for the
restricted simple roots, coroots and matrix to those of `KacMoody.A`. The finite sets of colours
exhaust the letters, the generators and the relations.

## Main definitions

* `KacMoody.colourLetter`, `KacMoody.colourGen`: the maps of letters and generators.

## Main statements

* `KacMoody.relabelling_colour`, `KacMoody.relabel_mem_rel`: letters, generators and relations
  go to those of `A`.
* `KacMoody.eventually_exists_mem_rel`: every relation comes from the large finite sets of
  colours.
-/

universe u u' v w

noncomputable section

namespace KacMoody

open PresentedBicategory Filter

variable {I : Type u} {J : Type u'} {X : Type v} [AddCommGroup X] (σ : J → I)

/-- The letters along a map of colours. -/
def colourLetter (l : Letter J) : Letter I := (l.1, σ l.2)

/-- The value on a letter. -/
@[simp]
theorem colourLetter_mk (e : ℤˣ) (i : J) : colourLetter σ (e, i) = (e, σ i) := rfl

/-- The letters along an injective map of colours. -/
theorem colourLetter_injective (hσ : Function.Injective σ) :
    Function.Injective (colourLetter σ) := by
  rintro ⟨e, i⟩ ⟨e', i'⟩ h
  simp only [colourLetter, Prod.mk.injEq] at h
  rw [h.1, hσ h.2]

variable (h : I → X →+ ℤ)

/-- The generators along a map of colours. -/
def colourGen : Gen J X (InvGen fun j => h (σ j)) → Gen I X (InvGen h)
  | Sum.inl (i, lam) => Gen.dot (σ i) lam
  | Sum.inr (Sum.inl (i, j, lam)) => Gen.cross (σ i) (σ j) lam
  | Sum.inr (Sum.inr (Sum.inl (i, lam))) => Gen.unit (σ i) lam
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, lam)))) => Gen.counit (σ i) lam
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j, lam))))) =>
      Gen.extra (Sum.inl (σ i, σ j, lam))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨(i, lam), n⟩))))) =>
      Gen.extra (Sum.inr (Sum.inl ⟨(σ i, lam), n⟩))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨(i, lam), n⟩))))) =>
      Gen.extra (Sum.inr (Sum.inr ⟨(σ i, lam), n⟩))

/-- The generators along an injective map of colours. -/
theorem colourGen_injective (hσ : Function.Injective σ) :
    Function.Injective (colourGen σ h) := by
  intro G G' e
  rcases G with ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨⟨i, lam⟩, n⟩ |
      ⟨⟨i, lam⟩, n⟩ <;>
    rcases G' with ⟨i', lam'⟩ | ⟨i', j', lam'⟩ | ⟨i', lam'⟩ | ⟨i', lam'⟩ | ⟨i', j', lam'⟩ |
      ⟨⟨i', lam'⟩, n'⟩ | ⟨⟨i', lam'⟩, n'⟩ <;>
    simp only [colourGen, Gen.dot, Gen.cross, Gen.unit, Gen.counit, Gen.extra, Sum.inl.injEq,
      Sum.inr.injEq, Prod.mk.injEq, Sigma.mk.injEq, reduceCtorEq, hσ.eq_iff] at e ⊢
  all_goals assumption

/-- Composable maps of colours compose on generators. -/
theorem colourGen_colourGen {K : Type*} (τ : K → J)
    (G : Gen K X (InvGen fun j => h (σ (τ j)))) :
    colourGen σ h (colourGen τ (fun j => h (σ j)) G) = colourGen (σ ∘ τ) h G := by
  rcases G with ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨⟨i, lam⟩, n⟩ |
      ⟨⟨i, lam⟩, n⟩ <;> rfl

variable (α : I → X)

/-- A map of colours respects actions, regions and boundary words. -/
theorem relabelling_colour :
    Relabelling (colourLetter σ) (colourGen σ h) (act fun j => α (σ j)) (act α)
      (Gen.reg (invReg fun j => h (σ j))) (Gen.reg (invReg h))
      (Gen.dom (invDom fun j => h (σ j))) (Gen.cod (invCod fun j => h (σ j)))
      (Gen.dom (invDom h)) (Gen.cod (invCod h)) where
  act_eq _ _ := rfl
  reg_eq G := by
    rcases G with ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨⟨i, lam⟩, n⟩ |
      ⟨⟨i, lam⟩, n⟩ <;> rfl
  dom_eq G := by
    rcases G with ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨⟨i, lam⟩, n⟩ |
      ⟨⟨i, lam⟩, n⟩ <;> rfl
  cod_eq G := by
    rcases G with ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨⟨i, lam⟩, n⟩ |
      ⟨⟨i, lam⟩, n⟩ <;> rfl

variable (k : Type w) [CommRing k]

/-- A dot along a map of colours. -/
theorem relabel_gen_dot (lam : X) (u : List (Letter J)) (i : J) (v : List (Letter J)) :
    relabel k (colourLetter σ) (colourGen σ h)
        (gen k (fun j => α (σ j)) lam u (Gen.dot i) v) =
      gen k α lam (u.map (colourLetter σ)) (Gen.dot (σ i)) (v.map (colourLetter σ)) := by
  rw [gen, gen, relabel_ι, (relabelling_colour σ h α).wordAct_map]
  rfl

/-- A crossing along a map of colours. -/
theorem relabel_gen_cross (lam : X) (u : List (Letter J)) (i j : J) (v : List (Letter J)) :
    relabel k (colourLetter σ) (colourGen σ h)
        (gen k (fun j => α (σ j)) lam u (Gen.cross i j) v) =
      gen k α lam (u.map (colourLetter σ)) (Gen.cross (σ i) (σ j))
        (v.map (colourLetter σ)) := by
  rw [gen, gen, relabel_ι, (relabelling_colour σ h α).wordAct_map]
  rfl

/-- A unit along a map of colours. -/
theorem relabel_gen_unit (lam : X) (u : List (Letter J)) (i : J) (v : List (Letter J)) :
    relabel k (colourLetter σ) (colourGen σ h)
        (gen k (fun j => α (σ j)) lam u (Gen.unit i) v) =
      gen k α lam (u.map (colourLetter σ)) (Gen.unit (σ i)) (v.map (colourLetter σ)) := by
  rw [gen, gen, relabel_ι, (relabelling_colour σ h α).wordAct_map]
  rfl

/-- A counit along a map of colours. -/
theorem relabel_gen_counit (lam : X) (u : List (Letter J)) (i : J) (v : List (Letter J)) :
    relabel k (colourLetter σ) (colourGen σ h)
        (gen k (fun j => α (σ j)) lam u (Gen.counit i) v) =
      gen k α lam (u.map (colourLetter σ)) (Gen.counit (σ i)) (v.map (colourLetter σ)) := by
  rw [gen, gen, relabel_ι, (relabelling_colour σ h α).wordAct_map]
  rfl

/-- A sideways crossing along a map of colours. -/
theorem relabel_sigma (lam : X) (i j : J) :
    relabel k (colourLetter σ) (colourGen σ h) (sigma k (fun j => α (σ j)) lam i j) =
      sigma k α lam (σ i) (σ j) := by
  simp [sigma, relabel_gen_unit, relabel_gen_cross, relabel_gen_counit]

/-- An inverse sideways crossing along a map of colours. -/
theorem relabel_psi (lam : X) (i j : J) :
    relabel k (colourLetter σ) (colourGen σ h) (psi k (fun j => h (σ j)) lam i j) =
      psi k h lam (σ i) (σ j) := by
  rw [psi, psi, relabel_ι]
  rfl

/-- An inverse cup along a map of colours. -/
theorem relabel_phi (lam : X) (i : J) (n : Fin (h (σ i) lam).toNat) :
    relabel k (colourLetter σ) (colourGen σ h) (phi k (fun j => h (σ j)) lam i n) =
      phi k h lam (σ i) n := by
  rw [phi, phi, relabel_ι]
  rfl

/-- An inverse cap along a map of colours. -/
theorem relabel_chi (lam : X) (i : J) (n : Fin (-h (σ i) lam).toNat) :
    relabel k (colourLetter σ) (colourGen σ h) (chi k (fun j => h (σ j)) lam i n) =
      chi k h lam (σ i) n := by
  rw [chi, chi, relabel_ι]
  rfl

variable (Q : I → I → MvPolynomial (Fin 2) k)

/-- The relations of the two presentations. -/
abbrev rel (lam : X) (x y : List (Letter I)) :
    Set (PreCell k (Letter I) (Gen I X (InvGen h))) :=
  coreRel k α Q lam x y ∪ invRel k α h lam x y

/-- The relations along an injective map of colours are relations. -/
theorem relabel_mem_rel (hσ : Function.Injective σ) (lam : X) (x y : List (Letter J))
    (ρ : PreCell k (Letter J) (Gen J X (InvGen fun j => h (σ j))))
    (hρ : ρ ∈ rel (fun j => h (σ j)) (fun j => α (σ j)) k (fun i j => Q (σ i) (σ j)) lam x y) :
    relabel k (colourLetter σ) (colourGen σ h) ρ ∈
      rel h α k Q lam (x.map (colourLetter σ)) (y.map (colourLetter σ)) := by
  rcases hρ with
    (⟨i, j, rfl, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, rfl⟩ |
      ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, j, l, hil, rfl, rfl, rfl⟩ |
      ⟨i, j, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩) |
    (⟨i, j, hij, rfl, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ |
      ⟨i, rfl, rfl, rfl⟩ | ⟨i, n, rfl, rfl, rfl⟩ | ⟨i, n, rfl, rfl, rfl⟩ |
      ⟨i, m, n, hmn, rfl, rfl, rfl⟩ | ⟨i, n, rfl, rfl, rfl⟩ | ⟨i, n, rfl, rfl, rfl⟩ |
      ⟨i, n, rfl, rfl, rfl⟩ | ⟨i, m, n, hmn, rfl, rfl, rfl⟩ | ⟨i, n, rfl, rfl, rfl⟩)
  all_goals
    simp only [map_sub, map_add, map_mul, map_one, map_sum, map_pow, KLRAlgebra.map_evalTwo,
      KLRAlgebra.map_divDiff, relabel_gen_dot, relabel_gen_cross, relabel_gen_unit,
      relabel_gen_counit, relabel_sigma, relabel_psi, relabel_phi, relabel_chi, List.map_cons,
      List.map_nil, colourLetter_mk]
  · exact .inl (.inl ⟨σ i, σ j, rfl, rfl, rfl⟩)
  · exact .inl (.inr (.inl ⟨σ i, σ j, hσ.ne hij, rfl, rfl, rfl⟩))
  · exact .inl (.inr (.inr (.inl ⟨σ i, σ j, hσ.ne hij, rfl, rfl, rfl⟩)))
  · exact .inl (.inr (.inr (.inr (.inl ⟨σ i, rfl, rfl, rfl⟩))))
  · exact .inl (.inr (.inr (.inr (.inr (.inl ⟨σ i, rfl, rfl, rfl⟩)))))
  · exact .inl (.inr (.inr (.inr (.inr (.inr (.inl ⟨σ i, σ j, σ l, hσ.ne hil, rfl, rfl, rfl⟩))))))
  · exact .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨σ i, σ j, rfl, rfl, rfl⟩)))))))
  · exact .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨σ i, rfl, rfl, rfl⟩))))))))
  · exact .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨σ i, rfl, rfl, rfl⟩))))))))
  · exact .inr (.inl ⟨σ i, σ j, hσ.ne hij, rfl, rfl, rfl⟩)
  · exact .inr (.inr (.inl ⟨σ i, σ j, hσ.ne hij, rfl, rfl, rfl⟩))
  · exact .inr (.inr (.inr (.inl ⟨σ i, rfl, rfl, rfl⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨σ i, rfl, rfl, rfl⟩))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨σ i, n, rfl, rfl, rfl⟩)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨σ i, n, rfl, rfl, rfl⟩))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨σ i, m, n, hmn, rfl, rfl, rfl⟩)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨σ i, n, rfl, rfl, rfl⟩))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨σ i, n, rfl, rfl, rfl⟩)))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨σ i, n, rfl, rfl, rfl⟩))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨σ i, m, n, hmn, rfl, rfl, rfl⟩)))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      ⟨σ i, n, rfl, rfl, rfl⟩)))))))))))

section Finite

omit [AddCommGroup X] in
/-- A colour lies in the large finite sets of colours. -/
theorem eventually_exists_colour (i : I) :
    ∀ᶠ s : Finset I in atTop, ∃ i₀ : s, (i₀ : I) = i := by
  filter_upwards [eventually_ge_atTop {i}] with s hs
  exact ⟨⟨i, Finset.singleton_subset_iff.1 hs⟩, rfl⟩

omit [AddCommGroup X] in
/-- A letter comes from the large finite sets of colours. -/
theorem eventually_exists_letter (l : Letter I) :
    ∀ᶠ s : Finset I in atTop, ∃ l₀, colourLetter (Subtype.val : s → I) l₀ = l := by
  filter_upwards [eventually_exists_colour l.2] with s ⟨i₀, e⟩
  exact ⟨(l.1, i₀), by rw [colourLetter_mk, e]⟩

/-- A generator comes from the large finite sets of colours. -/
theorem eventually_exists_gen (G : Gen I X (InvGen h)) :
    ∀ᶠ s : Finset I in atTop, ∃ G₀, colourGen (Subtype.val : s → I) h G₀ = G := by
  rcases G with ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨⟨i, lam⟩, n⟩ |
      ⟨⟨i, lam⟩, n⟩
  · filter_upwards [eventually_exists_colour i] with s ⟨a, e⟩
    subst e
    exact ⟨Gen.dot a lam, rfl⟩
  · filter_upwards [eventually_exists_colour i, eventually_exists_colour j]
      with s ⟨a, e⟩ ⟨b, e'⟩
    subst e e'
    exact ⟨Gen.cross a b lam, rfl⟩
  · filter_upwards [eventually_exists_colour i] with s ⟨a, e⟩
    subst e
    exact ⟨Gen.unit a lam, rfl⟩
  · filter_upwards [eventually_exists_colour i] with s ⟨a, e⟩
    subst e
    exact ⟨Gen.counit a lam, rfl⟩
  · filter_upwards [eventually_exists_colour i, eventually_exists_colour j]
      with s ⟨a, e⟩ ⟨b, e'⟩
    subst e e'
    exact ⟨Gen.extra (Sum.inl (a, b, lam)), rfl⟩
  · filter_upwards [eventually_exists_colour i] with s ⟨a, e⟩
    subst e
    exact ⟨Gen.extra (Sum.inr (Sum.inl ⟨(a, lam), n⟩)), rfl⟩
  · filter_upwards [eventually_exists_colour i] with s ⟨a, e⟩
    subst e
    exact ⟨Gen.extra (Sum.inr (Sum.inr ⟨(a, lam), n⟩)), rfl⟩

attribute [local simp] relabel_gen_dot relabel_gen_cross relabel_gen_unit relabel_gen_counit
  relabel_sigma relabel_psi relabel_phi relabel_chi KLRAlgebra.map_evalTwo KLRAlgebra.map_divDiff

/-- A relation comes from the large finite sets of colours. -/
theorem eventually_exists_mem_rel (lam : X) (x y : List (Letter I))
    (ρ : PreCell k (Letter I) (Gen I X (InvGen h))) (hρ : ρ ∈ rel h α k Q lam x y) :
    ∀ᶠ s : Finset I in atTop, ∀ x₀ y₀ : List (Letter s),
      x₀.map (colourLetter Subtype.val) = x → y₀.map (colourLetter Subtype.val) = y →
        ∃ ρ₀ ∈ rel (fun i : s => h i) (fun i => α i) k (fun i j => Q i j) lam x₀ y₀,
          relabel k (colourLetter Subtype.val) (colourGen Subtype.val h) ρ₀ = ρ := by
  have hinj : ∀ s : Finset I, Function.Injective (List.map (colourLetter (Subtype.val : s → I))) :=
    fun s => List.map_injective_iff.2 (colourLetter_injective _ Subtype.val_injective)
  rcases hρ with
    (⟨i, j, rfl, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, rfl⟩ |
      ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, j, l, hil, rfl, rfl, rfl⟩ |
      ⟨i, j, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩) |
    (⟨i, j, hij, rfl, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ |
      ⟨i, rfl, rfl, rfl⟩ | ⟨i, n, rfl, rfl, rfl⟩ | ⟨i, n, rfl, rfl, rfl⟩ |
      ⟨i, m, n, hmn, rfl, rfl, rfl⟩ | ⟨i, n, rfl, rfl, rfl⟩ | ⟨i, n, rfl, rfl, rfl⟩ |
      ⟨i, n, rfl, rfl, rfl⟩ | ⟨i, m, n, hmn, rfl, rfl, rfl⟩ | ⟨i, n, rfl, rfl, rfl⟩)
  · filter_upwards [eventually_exists_colour i, eventually_exists_colour j]
      with s ⟨a, e0⟩ ⟨b, e1⟩ x₀ y₀ ex ey
    subst e0 e1
    obtain rfl := hinj s (a₁ := x₀) (a₂ := [(1, a), (1, b)]) ex
    obtain rfl := hinj s (a₁ := y₀) (a₂ := [(1, a), (1, b)]) ey
    exact ⟨_, .inl (.inl (⟨a, b, rfl, rfl, rfl⟩)), by simp⟩
  · filter_upwards [eventually_exists_colour i, eventually_exists_colour j]
      with s ⟨a, e0⟩ ⟨b, e1⟩ x₀ y₀ ex ey
    subst e0 e1
    obtain rfl := hinj s (a₁ := x₀) (a₂ := [(1, a), (1, b)]) ex
    obtain rfl := hinj s (a₁ := y₀) (a₂ := [(1, b), (1, a)]) ey
    exact ⟨_, .inl (.inr (.inl (
      ⟨a, b, fun e => hij (congrArg Subtype.val e), rfl, rfl, rfl⟩))), by simp⟩
  · filter_upwards [eventually_exists_colour i, eventually_exists_colour j]
      with s ⟨a, e0⟩ ⟨b, e1⟩ x₀ y₀ ex ey
    subst e0 e1
    obtain rfl := hinj s (a₁ := x₀) (a₂ := [(1, a), (1, b)]) ex
    obtain rfl := hinj s (a₁ := y₀) (a₂ := [(1, b), (1, a)]) ey
    exact ⟨_, .inl (.inr (.inr (.inl (
      ⟨a, b, fun e => hij (congrArg Subtype.val e), rfl, rfl, rfl⟩)))), by simp⟩
  · filter_upwards [eventually_exists_colour i]
      with s ⟨a, e0⟩ x₀ y₀ ex ey
    subst e0
    obtain rfl := hinj s (a₁ := x₀) (a₂ := [(1, a), (1, a)]) ex
    obtain rfl := hinj s (a₁ := y₀) (a₂ := [(1, a), (1, a)]) ey
    exact ⟨_, .inl (.inr (.inr (.inr (.inl (⟨a, rfl, rfl, rfl⟩))))), by simp⟩
  · filter_upwards [eventually_exists_colour i]
      with s ⟨a, e0⟩ x₀ y₀ ex ey
    subst e0
    obtain rfl := hinj s (a₁ := x₀) (a₂ := [(1, a), (1, a)]) ex
    obtain rfl := hinj s (a₁ := y₀) (a₂ := [(1, a), (1, a)]) ey
    exact ⟨_, .inl (.inr (.inr (.inr (.inr (.inl (⟨a, rfl, rfl, rfl⟩)))))), by simp⟩
  · filter_upwards [eventually_exists_colour i, eventually_exists_colour j,
      eventually_exists_colour l]
      with s ⟨a, e0⟩ ⟨b, e1⟩ ⟨c, e2⟩ x₀ y₀ ex ey
    subst e0 e1 e2
    obtain rfl := hinj s (a₁ := x₀) (a₂ := [(1, a), (1, b), (1, c)]) ex
    obtain rfl := hinj s (a₁ := y₀) (a₂ := [(1, c), (1, b), (1, a)]) ey
    exact ⟨_, .inl (.inr (.inr (.inr (.inr (.inr (.inl (
      ⟨a, b, c, fun e => hil (congrArg Subtype.val e), rfl, rfl, rfl⟩))))))), by simp⟩
  · filter_upwards [eventually_exists_colour i, eventually_exists_colour j]
      with s ⟨a, e0⟩ ⟨b, e1⟩ x₀ y₀ ex ey
    subst e0 e1
    obtain rfl := hinj s (a₁ := x₀) (a₂ := [(1, a), (1, b), (1, a)]) ex
    obtain rfl := hinj s (a₁ := y₀) (a₂ := [(1, a), (1, b), (1, a)]) ey
    exact ⟨_, .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl (
      ⟨a, b, rfl, rfl, rfl⟩)))))))), by simp⟩
  · filter_upwards [eventually_exists_colour i]
      with s ⟨a, e0⟩ x₀ y₀ ex ey
    subst e0
    obtain rfl := hinj s (a₁ := x₀) (a₂ := [(1, a)]) ex
    obtain rfl := hinj s (a₁ := y₀) (a₂ := [(1, a)]) ey
    exact ⟨_, .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (
      ⟨a, rfl, rfl, rfl⟩))))))))), by simp⟩
  · filter_upwards [eventually_exists_colour i]
      with s ⟨a, e0⟩ x₀ y₀ ex ey
    subst e0
    obtain rfl := hinj s (a₁ := x₀) (a₂ := [(-1, a)]) ex
    obtain rfl := hinj s (a₁ := y₀) (a₂ := [(-1, a)]) ey
    exact ⟨_, .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (
      ⟨a, rfl, rfl, rfl⟩))))))))), by simp⟩
  · filter_upwards [eventually_exists_colour i, eventually_exists_colour j]
      with s ⟨a, e0⟩ ⟨b, e1⟩ x₀ y₀ ex ey
    subst e0 e1
    obtain rfl := hinj s (a₁ := x₀) (a₂ := [(1, a), (-1, b)]) ex
    obtain rfl := hinj s (a₁ := y₀) (a₂ := [(1, a), (-1, b)]) ey
    exact ⟨_, .inr (.inl (⟨a, b, fun e => hij (congrArg Subtype.val e), rfl, rfl, rfl⟩)), by simp⟩
  · filter_upwards [eventually_exists_colour i, eventually_exists_colour j]
      with s ⟨a, e0⟩ ⟨b, e1⟩ x₀ y₀ ex ey
    subst e0 e1
    obtain rfl := hinj s (a₁ := x₀) (a₂ := [(-1, b), (1, a)]) ex
    obtain rfl := hinj s (a₁ := y₀) (a₂ := [(-1, b), (1, a)]) ey
    exact ⟨_, .inr (.inr (.inl (
      ⟨a, b, fun e => hij (congrArg Subtype.val e), rfl, rfl, rfl⟩))), by simp⟩
  · filter_upwards [eventually_exists_colour i]
      with s ⟨a, e0⟩ x₀ y₀ ex ey
    subst e0
    obtain rfl := hinj s (a₁ := x₀) (a₂ := [(1, a), (-1, a)]) ex
    obtain rfl := hinj s (a₁ := y₀) (a₂ := [(1, a), (-1, a)]) ey
    exact ⟨_, .inr (.inr (.inr (.inl (⟨a, rfl, rfl, rfl⟩)))), by simp⟩
  · filter_upwards [eventually_exists_colour i]
      with s ⟨a, e0⟩ x₀ y₀ ex ey
    subst e0
    obtain rfl := hinj s (a₁ := x₀) (a₂ := [(-1, a), (1, a)]) ex
    obtain rfl := hinj s (a₁ := y₀) (a₂ := [(-1, a), (1, a)]) ey
    exact ⟨_, .inr (.inr (.inr (.inr (.inl (⟨a, rfl, rfl, rfl⟩))))), by simp⟩
  · filter_upwards [eventually_exists_colour i]
      with s ⟨a, e0⟩ x₀ y₀ ex ey
    subst e0
    obtain rfl := hinj s (a₁ := x₀) (a₂ := [(-1, a), (1, a)]) ex
    obtain rfl := hinj s (a₁ := y₀) (a₂ := []) ey
    exact ⟨_, .inr (.inr (.inr (.inr (.inr (.inl (⟨a, n, rfl, rfl, rfl⟩)))))), by simp⟩
  · filter_upwards [eventually_exists_colour i]
      with s ⟨a, e0⟩ x₀ y₀ ex ey
    subst e0
    obtain rfl := hinj s (a₁ := x₀) (a₂ := []) ex
    obtain rfl := hinj s (a₁ := y₀) (a₂ := [(-1, a), (1, a)]) ey
    exact ⟨_, .inr (.inr (.inr (.inr (.inr (.inr (.inl (⟨a, n, rfl, rfl, rfl⟩))))))), by simp⟩
  · filter_upwards [eventually_exists_colour i]
      with s ⟨a, e0⟩ x₀ y₀ ex ey
    subst e0
    obtain rfl := hinj s (a₁ := x₀) (a₂ := []) ex
    obtain rfl := hinj s (a₁ := y₀) (a₂ := []) ey
    exact ⟨_, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (
      ⟨a, m, n, hmn, rfl, rfl, rfl⟩)))))))), by simp⟩
  · filter_upwards [eventually_exists_colour i]
      with s ⟨a, e0⟩ x₀ y₀ ex ey
    subst e0
    obtain rfl := hinj s (a₁ := x₀) (a₂ := []) ex
    obtain rfl := hinj s (a₁ := y₀) (a₂ := []) ey
    exact ⟨_, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (
      ⟨a, n, rfl, rfl, rfl⟩))))))))), by simp⟩
  · filter_upwards [eventually_exists_colour i]
      with s ⟨a, e0⟩ x₀ y₀ ex ey
    subst e0
    obtain rfl := hinj s (a₁ := x₀) (a₂ := [(1, a), (-1, a)]) ex
    obtain rfl := hinj s (a₁ := y₀) (a₂ := []) ey
    exact ⟨_, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (
      ⟨a, n, rfl, rfl, rfl⟩)))))))))), by simp⟩
  · filter_upwards [eventually_exists_colour i]
      with s ⟨a, e0⟩ x₀ y₀ ex ey
    subst e0
    obtain rfl := hinj s (a₁ := x₀) (a₂ := []) ex
    obtain rfl := hinj s (a₁ := y₀) (a₂ := [(1, a), (-1, a)]) ey
    exact ⟨_, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (
      ⟨a, n, rfl, rfl, rfl⟩))))))))))), by simp⟩
  · filter_upwards [eventually_exists_colour i]
      with s ⟨a, e0⟩ x₀ y₀ ex ey
    subst e0
    obtain rfl := hinj s (a₁ := x₀) (a₂ := []) ex
    obtain rfl := hinj s (a₁ := y₀) (a₂ := []) ey
    exact ⟨_, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (
      ⟨a, m, n, hmn, rfl, rfl, rfl⟩)))))))))))), by simp⟩
  · filter_upwards [eventually_exists_colour i]
      with s ⟨a, e0⟩ x₀ y₀ ex ey
    subst e0
    obtain rfl := hinj s (a₁ := x₀) (a₂ := []) ex
    obtain rfl := hinj s (a₁ := y₀) (a₂ := []) ey
    exact ⟨_, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (
      ⟨a, n, rfl, rfl, rfl⟩)))))))))))), by simp⟩

end Finite

end KacMoody
