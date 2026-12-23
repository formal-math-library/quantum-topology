import Canon.Computability.RandomAccessMachine

namespace Computability

namespace RAM

/-- In the memory `m[0] = 2`, `m[1] = -1`, `m[2] = 7`, other cells `0`: `m[1]` addresses the cell
`1` (though `m[1] < 0`), `m[m[0]]` the cell `2`, and `m[m[1]]` no cell.
Catalogue: nt-def-random-access-machine. -/
theorem dest_addr_values :
    Dest.addr (initState [2, -1, 7]).mem (.direct 1) = some 1 ∧
      Dest.addr (initState [2, -1, 7]).mem (.indirect 0) = some 2 ∧
      Dest.addr (initState [2, -1, 7]).mem (.indirect 1) = none :=
  ⟨by decide, by decide, by decide⟩

/-- In the memory `m[0] = 2`, `m[1] = -1`, `m[2] = 7`, other cells `0`: the constant `4` has
value `4`, `m[1]` has value `-1`, `m[m[0]]` has value `7`, and `m[m[1]]` has none.
Catalogue: nt-def-random-access-machine. -/
theorem operand_eval_values :
    Operand.eval (initState [2, -1, 7]).mem (.const 4) = some 4 ∧
      Operand.eval (initState [2, -1, 7]).mem (.cell (.direct 1)) = some (-1) ∧
      Operand.eval (initState [2, -1, 7]).mem (.cell (.indirect 0)) = some 7 ∧
      Operand.eval (initState [2, -1, 7]).mem (.cell (.indirect 1)) = none :=
  ⟨by decide, by decide, by decide, by decide⟩

end RAM

end Computability
